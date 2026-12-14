import MossWeave101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def fuel (s:List V) (d:Nat) (G:V×V→Prop) (w:V×V→Nat) :=
  d*C d*total (box s s) (bill G d w)
def tank (d:Nat):=d*C d*(48*d*d)

theorem tank_bound (s:List V) (G:V×V→Prop) (u:Fits d c w):
    fuel s d G w≤tank d*s.length^2:=by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_le (box s s) (bill G d w)
    (48*d*d) (fun p _=>price_le (u.1 p) _))) ?_
  rw [box_length]
  unfold tank;grind

theorem cycle (step:0<d) (kp:0<k) (bd:∀x,c x<k) (g:Fits d c w)
    (p:d*count (box s s) (breach s d k c G)≥4*s.length^2):
    ∃c':V→Nat,∃w':V×V→Nat,(∀x,c' x<next k) ∧ Finer c c' ∧ Fits d c' w' ∧
      fuel s d G w+s.length^2≤fuel s d G w':=by
  let i (j:Nat×Nat):=Classical.choose (g.choose j)
  have hv (j:Nat×Nat):i j≤4*d ∧ ∀p,mark c p=j→w p=i j:= Classical.choose_spec (g.choose j)
  have h (j:Nat×Nat):=stage (G:=G) (k:=k) (n:=s.length) (X:=block s c j.1) (Y:=block s c j.2) step
    (hv j).1 (breach s d k c G) (fun _ h=>fault_on (u:=j) h)
  let P (j:Nat×Nat):= Classical.choose (h j)
  have h' (j:Nat×Nat):=Classical.choose_spec (h j)
  let Q (j:Nat×Nat):=Classical.choose (h' j)
  have h'' (j:Nat×Nat):=Classical.choose_spec (h' j)
  let a (j:Nat×Nat):=Classical.choose (h'' j)
  have dv (j:Nat×Nat):=Classical.choose_spec (h'' j)
  obtain ⟨c',b,f,g'⟩:=woven (i:=i) (j:=a) bd (fun j=>(hv j).1) (fun j=>(dv j).1) P Q
  let z:=shift c i a P Q
  refine ⟨c',z,b,f,g',?_⟩
  have m:total (cards k) (fun j=>
        k^2*(d*total (room s c j) (fun u=>yes (breach s d k c G u))+
            d*C d*total (room s c j) (bill G d w))) ≤
      total (cards k) (fun j=>s.length^2+k^2*((room s c j).length +
            d*C d*total (room s c j) (bill G d z))):=by
    refine total_mono _ fun j _=>?_
    have u:total (room s c j) (bill G d w)=chargeOn G d (i j) (room s c j):=
      agree fun p hp=>by simp only [bill,(hv j).2 _ (marked hp)]
    have v:total (room s c j) (bill G d z)=
        total (room s c j) (bill G d (staged (i j) (a j) (P j) (Q j))):=
      agree fun p hp=>by simp only [bill,z,shift,marked hp]
    rw [u,v,←count_total]
    exact (dv j).2
  rw [total_const,total_plus,total_const,total_const,
    rooms _ bd,rooms _ bd,←count_total,total_plus,total_flat,cards_size,
    total_const,total_plus,rooms_size _ bd,total_const,rooms _ bd,←Nat.mul_add] at m
  have a':=Nat.le_of_mul_le_mul_left m (Nat.pow_pos kp)
  unfold fuel;omega

end
end Array101.Moss
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def power:Nat→Nat
  | 0=>1
  | j+1=>next (power j)

theorem power_pos (i:Nat):0<power i:=by
  induction i with
  | zero=>exact Nat.zero_lt_one
  | succ _ ih=>exact Nat.mul_pos ih (Nat.pow_pos (by omega))

def Fine (s:List V) (d k:Nat) (c:V→Nat) (G:V×V→Prop) :=
  d*count (box s s) (breach s d k c G)<4*s.length^2

theorem peak (s:List V) (g h l:V×V→Prop) (dp:0<d) (i:Nat) :
    (∃j:Nat,j<i ∧ ∃c:V→Nat,(∀x,c x<power j) ∧ Fine s d (power j) c g ∧
      Fine s d (power j) c h ∧ Fine s d (power j) c l) ∨
    ∃c:V→Nat,∃r u v:V×V→Nat,(∀x,c x<power i) ∧ Fits d c r ∧ Fits d c u ∧ Fits d c v ∧
      i*s.length^2≤fuel s d g r+fuel s d h u+fuel s d l v:=by
  induction i with
  | zero=>
    right
    have ok:Fits d (fun _:V=>0) (fun _=>0):=⟨fun _=>Nat.zero_le _,fun _ _ _=>rfl⟩
    exact ⟨_,_,_,_,fun _=>Nat.zero_lt_one,ok,ok,ok,by rw [Nat.zero_mul];omega⟩
  | succ i ih=>
    rcases ih with ⟨j,o,q⟩|⟨c,r,u,v,bd,fr,fu,fv,b⟩
    · exact .inl ⟨j,by omega,q⟩
    rw [Nat.succ_mul]
    by_cases p:Fine s d (power i) c g
    · by_cases q:Fine s d (power i) c h
      · by_cases z:Fine s d (power i) c l
        · exact .inl ⟨i,by omega,_,bd,p,q,z⟩
        obtain ⟨c',w,b',a,fw,z⟩:=cycle dp (power_pos i) bd fv
          (Nat.le_of_not_lt (show ¬(d*count (box s s) (breach s d (power i) c l)<_) from z))
        exact .inr ⟨c',r,u,w,b',fr.pass a,fu.pass a,fw,by omega⟩
      obtain ⟨c',w,b',a,fw,z⟩:=cycle dp (power_pos i) bd fu
        (Nat.le_of_not_lt (show ¬(d*count (box s s) (breach s d (power i) c h)<_) from q))
      exact .inr ⟨c',r,w,v,b',fr.pass a,fw,fv.pass a,by omega⟩
    obtain ⟨c',w,b',a,fw,z⟩:=cycle dp (power_pos i) bd fr
      (Nat.le_of_not_lt (show ¬(d*count (box s s) (breach s d (power i) c g)<_) from p))
    exact .inr ⟨c',w,u,v,b',fw,fu.pass a,fv.pass a,by omega⟩

theorem regular (s:List V) (g h l:V×V→Prop) (dp:0<d) (sp:0<s.length):
    ∃k:Nat,0<k ∧ k≤power (3*tank d) ∧ ∃c:V→Nat,(∀x,c x<k) ∧
       Fine s d k c g ∧ Fine s d k c h ∧ Fine s d k c l:=by
  rcases peak s g h l dp (3*tank d+1) with ⟨i,b,q⟩|⟨c,r,u,v,_,fr,fu,fv,b⟩
  · refine ⟨power i,power_pos i,?_,q⟩
    have a:i≤3*tank d:=by omega
    clear b q
    generalize 3*tank d=j at *
    induction a with
    | refl=>exact Nat.le_refl _
    | step u ih=>exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · have a:=tank_bound s g fr
    have e:=tank_bound s h fu
    have z:=tank_bound s l fv
    have p:0<s.length^2:=Nat.pow_pos sp
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at b
    omega

end
end Array101.Moss
#print axioms Array101.Moss.regular

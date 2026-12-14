import MossCount101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def price (d i:Nat) (b:Prop) := (4*d)^2 - i^2 + (8*d*i)*yes b
def bill (G:V×V→Prop) (d:Nat) (w:V×V→Nat) (p:V×V) := price d (w p) (G p)
def chargeOn (G:V×V→Prop) (d i:Nat) (l:List (V×V)) :=
  total l (bill G d (fun _=>i))
def Dense (d:Nat) (G:V×V→Prop) (X Y:List V) :=
  (box X Y).length ≤ d*count (box X Y) G
def Rich (d:Nat) (G:V×V→Prop) (X Y:List V) :=
  ∀p q:V→Prop, X.length≤2*d*count X p → Y.length≤2*d*count Y q →
    Dense (2*d) G (select X p) (select Y q)

theorem price_le (bound:i≤4*d) (b:Prop): price d i b≤48*d*d:=by
  have k:=Nat.mul_le_mul_left (8*d) bound
  by_cases p:b <;>simp only [price,yes,p,if_true,if_false,Nat.mul_one,Nat.mul_zero] <;>grind

theorem charge_eq (G:V×V→Prop) (l:List (V×V)) (dp:i≤4*d):
    chargeOn G d i l+l.length*(i*i)=l.length*(4*d)^2 + 8*d*i*count l G:=by
  unfold chargeOn bill price
  rw [total_plus,total_flat,total_const,←count_total]
  have q:=Nat.mul_le_mul dp dp
  rw [Nat.pow_two i,Nat.pow_two]
  have p:=congrArg (fun a=>l.length*a) (Nat.sub_add_cancel q)
  simp only [Nat.mul_add] at p
  omega

theorem increase (l:List (V×V)) (p:0<d) (f:l.length≤d*count l G)
    (g:i≤2):chargeOn G d i l + l.length ≤chargeOn G d (i+1) l:=by
  have a:=charge_eq G l (show i≤4*d by omega)
  have b:=charge_eq G l (show i+1≤4*d by omega)
  have u:=Nat.mul_le_mul_left 8 f
  have v:=Nat.mul_le_mul_left l.length g
  grind

theorem decrease (l:List (V×V)) (f:2*d*count l G≤l.length)
    (g:2≤i) (z:i+1≤4*d):chargeOn G d (i+1) l + l.length ≤chargeOn G d i l:=by
  have a:=charge_eq G l (show i≤4*d by omega)
  have b:=charge_eq G l z
  have u:=Nat.mul_le_mul_left 4 f
  have v:=Nat.mul_le_mul_left l.length g
  grind

def C (d:Nat) := (2*d)^2
def staged (i j:Nat) (p q:V→Prop) (v:V×V) := if hit p q v then j else i

theorem slash (X Y:List V) (p q:V→Prop) (u:X.length≤2*d*count X p)
    (v:Y.length≤2*d*count Y q) (a:2*d*count (box (select X p) (select Y q)) G≤
    (box (select X p) (select Y q)).length)
    (g:2≤i) (z:i+1≤4*d):
    chargeOn G d (i+1) (box X Y)*C d + (box X Y).length ≤
      total (box X Y) (bill G d (staged (i+1) i p q))*C d:=by
  have f:=decrease _ a g z
  rw [←crop] at f
  have uu:=sumPart (box X Y) (hit p q) (bill G d (fun _=>i+1))
  have vv:=sumPart (box X Y) (hit p q) (bill G d (staged (i+1) i p q))
  rw [agree (t:=select (box X Y) (hit p q)) (f:=bill G d (staged (i+1) i p q))
       (g:=bill G d (fun _=>i)) (fun _ h=>by simp only [bill,staged,if_pos (select_in h).2]),
      agree (t:=select (box X Y) (fun w=>¬hit p q w)) (f:=bill G d (staged (i+1) i p q))
       (g:=bill G d (fun _=>i+1)) (fun _ h=>by simp only [bill,staged,if_neg (select_in h).2])] at vv
  unfold chargeOn at *
  have a':total (box X Y) (bill G d (fun _=>i+1))+(select (box X Y) (hit p q)).length ≤
      total (box X Y) (bill G d (staged (i+1) i p q)):=by omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (C d) a')
  rw [Nat.add_mul]
  apply Nat.add_le_add_left
  rw [crop,box_length,box_length]
  change X.length*Y.length ≤ count X p*count Y q*(2*d)^2
  exact Nat.le_trans (Nat.mul_le_mul u v) (by grind)

end
end Array101.Moss
#print axioms Array101.Moss.slash

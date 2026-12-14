import MossPrice101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def Calm (d k n:Nat) (G:V×V→Prop) (X Y:List V) :=
  n^2≤d*k^2*(box X Y).length ∧ Rich d G X Y

def breach (s:List V) (d k:Nat) (c:V→Nat) (G:V×V→Prop) (u:V×V) :=
  G u ∧ ¬Calm d k s.length G (block s c (c u.1)) (block s c (c u.2))

theorem boost (dp:0<d) (bd:i≤4*d) (v:Dense d G X Y)
    (f:¬Rich d G X Y):
    ∃p q:V→Prop,∃j:Nat,j≤4*d ∧
      chargeOn G d i (box X Y)*C d+(box X Y).length ≤
      total (box X Y) (bill G d (staged i j p q))*C d:=by
  by_cases g:i≤2
  · refine ⟨fun _=>True,fun _=>True,i+1,by omega,?_⟩
    have w:staged i (i+1) (fun _:V=>True) (fun _=>True)=fun _=>i+1:=by
      funext u; simp [staged,hit]
    rw [w]
    have z:=Nat.mul_le_mul_right (C d) (increase _ dp v g)
    rw [Nat.add_mul] at z
    refine Nat.le_trans (Nat.add_le_add_left ?_ _) z
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have :∃p q:V→Prop,X.length≤2*d*count X p ∧ Y.length≤2*d*count Y q ∧
      ¬Dense (2*d) G (select X p) (select Y q):=by
    apply Classical.byContradiction; intro no
    exact f fun p q a b=>Classical.byContradiction (fun h=>no ⟨p,q,a,b,h⟩)
  obtain ⟨p,q,u,v,bad⟩:=this
  refine ⟨p,q,i-1,by omega,?_⟩
  obtain ⟨j,rfl⟩:∃j,i=j+1:=⟨i-1,by omega⟩
  rw [Nat.add_sub_cancel]
  exact slash X Y p q u v (Nat.le_of_not_le bad) (by omega) bd

theorem stage (dp:0<d) (bd:i≤4*d)
    (fault:V×V→Prop) (cover:∀u∈box X Y, fault u→G u ∧ ¬Calm d k n G X Y):
    ∃p q:V→Prop,∃j:Nat,j≤4*d ∧
    k^2*(d*count (box X Y) fault + d*C d*chargeOn G d i (box X Y)) ≤
    n^2+k^2*((box X Y).length + d*C d*total (box X Y) (bill G d (staged i j p q))):=by
  by_cases small:k^2*(d*count (box X Y) fault)≤n^2+k^2*(box X Y).length
  · refine ⟨fun _=>False,fun _=>False,i,bd,?_⟩
    have q:staged i i (fun _:V=>False) (fun _=>False)=fun _=>i:=by
      funext u; simp [staged]
    rw [q,Nat.mul_add,Nat.mul_add (k^2) (box X Y).length,←Nat.add_assoc]
    exact Nat.add_le_add_right small _
  have quiet : ¬Calm d k n G X Y:=by
    intro h
    have u:=total_le (box X Y) (fun p=>yes (fault p)) 0 (fun p l=>by
      have z:¬fault p:=fun a=>(cover p l a).2 h
      simp [yes,z])
    rw [←count_total,Nat.mul_zero] at u
    exact small (by rw [Nat.eq_zero_of_le_zero u,Nat.mul_zero,Nat.mul_zero];omega)
  have y:=count_mono (box X Y) (p:=fault) (q:=G) (fun u h h'=> (cover u h h').1)
  have dn:Dense d G X Y:=by
    apply Classical.byContradiction
    intro a
    have m:=Nat.mul_le_mul_left (k^2) (Nat.le_trans (Nat.mul_le_mul_left d y) (Nat.le_of_not_le a))
    exact small (Nat.le_trans m (Nat.le_add_left ..))
  have size:n^2≤d*k^2*(box X Y).length:=by
    have u:=Nat.mul_le_mul_left (k^2*d) (cntCap (box X Y) fault)
    rw [Nat.mul_assoc] at u
    rw [Nat.mul_comm d]
    omega
  obtain ⟨p,q,j,jb,g⟩:=boost dp bd dn (fun z=>quiet ⟨size,z⟩)
  refine ⟨p,q,j,jb,?_⟩
  have t:=Nat.mul_le_mul_left d (Nat.le_trans (Nat.add_le_add_left (cntCap _ fault) _) g)
  refine Nat.le_trans (Nat.mul_le_mul_left (k^2) ?_) (Nat.le_add_left ..)
  refine Nat.le_trans ?_ (Nat.le_add_left ..)
  refine Nat.le_trans ?_ (Nat.le_trans t (Nat.le_of_eq ?_))
  · exact Nat.le_of_eq (by grind)
  · grind

end
end Array101.Moss
#print axioms Array101.Moss.stage

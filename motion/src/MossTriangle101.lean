import MossReg101
namespace Array101.Moss
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box sumPart)
noncomputable section
set_option maxHeartbeats 960000
variable {V E H : Type} {s X Y Z:List V} {t l:List E}
  {d m n k r h i j b B M : Nat} {c c' : V→Nat} {G G' G'' : V×V→Prop} {w : V×V→Nat}


def wing (G:V×V→Prop) (x:V) (y:V) := G (x,y)
def low (d:Nat) (G:V×V→Prop) (Y:List V) (x:V) :=
  2*d*count Y (wing G x)<Y.length

theorem all_true (X:List V):select X (fun _=>True)=X:=by simp [select]

theorem rare (xp:0<X.length) (dp:0<d) (h:Rich d G X Y):
    2*d*count X (low d G Y)<X.length:=by
  by_cases a:X.length≤2*d*count X (low d G Y)
  · have b:Y.length≤2*d*count Y (fun _=>True):=by
      change Y.length≤2*d*(select Y (fun _=>True)).length
      rw [all_true];exact Nat.le_mul_of_pos_left _ (by omega)
    have v:=h _ _ a b
    rw [all_true,Dense,box_length,row_count] at v
    let L:=select X (low d G Y)
    have p:0<L.length:=by
      have t:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le xp a); exact t
    have q:total L (fun x=>2*d*count Y (wing G x)+1)≤L.length*Y.length:=
      total_le _ _ _ fun x u=>Nat.succ_le_of_lt (select_in u).2
    rw [total_plus,total_const,total_flat,Nat.mul_one] at q
    exact False.elim ((Nat.not_le_of_gt (Nat.lt_add_of_pos_right p)) (Nat.le_trans q v))
  exact Nat.lt_of_not_le a

def both (g h l:V×V→Prop) (x:V) (q:V×V) := g (x,q.1) ∧ h (x,q.2) ∧ l q
def tri (s:List V) (g h l:V×V→Prop) :=
  total s (fun x=>count (box s s) (both g h l x))

theorem wedge (ys:Y⊆s) (zs:Z⊆s) (yp:Y.Nodup) (zp:Z.Nodup) (h:Rich d G'' Y Z)
    (x:V) (a:¬low d G Y x) (b:¬low d G' Z x):
    Y.length*Z.length ≤ (2*d)^3*count (box s s) (both G G' G'' x):=by
  have u:=Nat.le_of_not_lt a; have v:=Nat.le_of_not_lt b
  have j:=h (wing G x) (wing G' x) u v
  unfold Dense at j
  let A:=select Y (wing G x);let B:=select Z (wing G' x)
  have t:count (box A B) G''≤count (box s s) (both G G' G'' x):=by
    have nd: (select (box A B) G'').Nodup :=
      List.Nodup.sublist List.filter_sublist (cleanBox (yp.sublist List.filter_sublist)
        (zp.sublist List.filter_sublist))
    refine nd.length_le_of_subset (l₂:=select (box s s) (both G G' G'' x)) ?_
    intro p q
    obtain ⟨e,f⟩:=select_in q
    obtain ⟨i,z⟩:=mem_box.mp e
    exact selected.mpr ⟨mem_box.mpr ⟨ys (select_in i).1,zs (select_in z).1⟩,
      (select_in i).2,(select_in z).2,f⟩
  refine Nat.le_trans (Nat.mul_le_mul u v) ?_
  have g:=Nat.mul_le_mul_left ((2*d)^2) (Nat.le_trans j (Nat.mul_le_mul_left _ t))
  rw [box_length] at g
  change 2*d*A.length*(2*d*B.length)≤_
  refine Nat.le_trans ?_ (Nat.le_trans g ?_)
  · exact Nat.le_of_eq (by unfold A B;grind)
  · exact Nat.le_of_eq (by grind)

theorem many (xs:X.Sublist s) (ys:Y⊆s) (zs:Z⊆s) (yn:Y.Nodup) (zn:Z.Nodup)
    (dp:2≤d) (xp:0<X.length) (p:Rich d G X Y) (q:Rich d G' X Z) (r:Rich d G'' Y Z):
    X.length*Y.length*Z.length ≤ 2*(2*d)^3*tri s G G' G'':=by
  let P (x:V):=¬low d G Y x ∧ ¬low d G' Z x
  have sp:X.length≤2*count X P:=by
    have a:=rare xp (by omega) p
    have b:=rare xp (by omega) q
    have e:=Nat.mul_le_mul_right (count X (low d G Y)) (show 4≤2*d by omega)
    have g:=Nat.mul_le_mul_right (count X (low d G' Z)) (show 4≤2*d by omega)
    have f:X.length≤count X P+count X (low d G Y)+count X (low d G' Z):=by
      rw [count_total,count_total,count_total,←total_plus,←total_plus]
      have t:=total_flat X 1
      rw [Nat.mul_one] at t
      rw [←t]
      apply total_mono
      intro x _
      unfold P yes
      split <;>split <;>split <;>grind
    omega
  have ok:total X (fun x=>Y.length*Z.length*yes (P x)) ≤
      total X (fun x=>(2*d)^3*count (box s s) (both G G' G'' x)):=by
    refine total_mono _ (fun x _=>?_)
    by_cases v:P x
    · rw [show yes (P x)=1 by simp [yes,v],Nat.mul_one]
      exact wedge ys zs yn zn r x v.1 v.2
    simp [yes,v]
  rw [total_const,total_const,←count_total] at ok
  have cap:total X (fun x=>count (box s s) (both G G' G'' x))≤tri s G G' G'':=by
    exact total_sub xs _
  have c:=Nat.mul_le_mul_left (Y.length*Z.length) sp
  have t:=Nat.mul_le_mul_left 2 (Nat.le_trans ok (Nat.mul_le_mul_left _ cap))
  exact Nat.le_trans (Nat.le_of_eq (show X.length*Y.length*Z.length=Y.length*Z.length*X.length by grind))
    (Nat.le_trans c (Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans t (Nat.le_of_eq (by grind)))))

end
end Array101.Moss
#print axioms Array101.Moss.many

import ApertureReversal101
/- Arbitrary nested fields with a finite common budget of controls.
   Charge each genuinely transcendental enlargement once. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {x y z u v a c : K} {b l r p q : List K}
  {S T U W : K→Prop} {d k m n : Nat}


omit [Field K] in
theorem Below.trans (a : Below S T) (b : Below T U) : Below S U := fun _ u=>b (a u)
omit [Field K] in
theorem Below.self (S : K→Prop) : Below S S := fun _ u=>u

theorem Gen.down (s : Below S T) (c : r⊆l) : Below (Gen S r) (Gen T l) :=
  Gen.into (Gen.base _ _) (s.trans (Gen.sub _ _)) (fun _ e=>Gen.has _ (c e))

theorem essential (s : Base S) (ind : ¬Dep S x) (dep : Dep (Gen S b) x) :
    ∃(y:K) (r:List K),r.length+1=b.length ∧ b⊆y::r ∧
      Dep (Gen (Gen S r) [x]) y := by
  induction b with
  | nil =>
    exact (ind (dep.lift (Gen.into s (Below.self _) (by simp)))).elim
  | cons z b ih =>
    by_cases a : Dep (Gen S b) x
    · obtain ⟨y,r,h,g,d⟩ := ih a
      refine ⟨y,z::r,by rw [List.length_cons,List.length_cons];omega,?_,
        d.lift (Gen.down (Gen.down (Below.self _) (List.subset_cons_of_subset _
          (List.Subset.refl _))) (List.Subset.refl _))⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · simp
      · have j := g e;simp only [List.mem_cons] at j ⊢;grind
    have b0 := Gen.base S b
    refine ⟨z,b,rfl,List.Subset.refl _,reverse b0 a (dep.lift ?_)⟩
    refine Gen.into (Gen.base _ _) ((Gen.sub S b).trans (Gen.sub _ _)) ?_
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact Gen.has _ (by simp)
    · exact Gen.sub _ _ (Gen.has _ e)

theorem replace (s : Base S) (u : Base U) (above : Below S T)
    (h : FiniteOver (Gen S b) U) (xt : T x) (xu : U x) (ind : ¬Dep S x) :
    ∃r:List K,r.length+1=b.length ∧ FiniteOver (Gen T r) U := by
  obtain ⟨y,r,e,c,m⟩ := essential s ind (h.dep (Gen.base _ _) u xu)
  have gv := Gen.base T r
  have d : Dep (Gen T r) y := by
    refine m.lift (Gen.into gv (Gen.down above (List.Subset.refl _)) ?_)
    intro i hi
    rw [List.mem_singleton.mp hi];exact Gen.sub _ _ xt
  have g := Gen.base (Gen T r) [y]
  refine ⟨r,e,(d.single gv).trans g (h.lift ?_)⟩
  refine Gen.into g (above.trans ((Gen.sub T r).trans (Gen.sub _ _))) ?_
  intro i hi
  rcases List.mem_cons.mp (c hi) with rfl|p
  · exact Gen.has _ (by simp)
  · exact Gen.sub _ _ (Gen.has _ p)

open CapAD101 (tick)

def jumps (R : Nat→K→Prop) : Nat→Nat
| 0 => 0
| n+1 => jumps R n + tick (¬ FiniteOver (R n) (R (n+1)))

theorem drift (R : Nat→K→Prop) (u : Base U)
    (subs : ∀j≤m, Below (R j) U) (base : ∀j≤m,Base (R j))
    (rise : ∀j<m,Below (R j) (R (j+1)))
    (step : ∀j<m,¬FiniteOver (R j) (R (j+1)) → ∃x, R (j+1) x ∧ ¬Dep (R j) x)
    (h : FiniteOver (Gen (R 0) b) U) :
    ∃p:List K,jumps R m+p.length=b.length ∧ FiniteOver (Gen (R m) p) U := by
  induction m with
  | zero => exact ⟨b,by simp [jumps],h⟩
  | succ m ih =>
    obtain ⟨p,a,w⟩ := ih (fun j e=>subs j (by omega)) (fun j e=>base j (by omega))
      (fun j e=>rise j (by omega)) (fun j e=>step j (by omega))
    have z := rise m (by omega)
    by_cases fin : FiniteOver (R m) (R (m+1))
    · exact ⟨p,by simp only [jumps,tick,if_neg (not_not.mpr fin)];omega,
        w.lift (Gen.down z (List.Subset.refl _))⟩
    obtain ⟨x,xh,bad⟩ := step m (by omega) fin
    obtain ⟨r,e,more⟩ := replace (base m (by omega)) u z w xh
      (subs _ (Nat.le_refl _) xh) bad
    exact ⟨r,by simp only [jumps,tick,if_pos fin];omega,more⟩


theorem adjunction_gap (s : Base S) (b : List K) (up : Below T S)
    (bad : ¬FiniteOver S (Gen T b)) : ∃x, Gen T b x ∧ ¬Dep S x := by
  apply Classical.byContradiction
  intro no
  exact bad ((finite_gen s (l:=b) (fun y hy=>Classical.byContradiction
    fun d=>no ⟨y,Gen.has _ hy,d⟩)).thin (Gen.down up (List.Subset.refl _)))

theorem strict_count (B : Nat→List K) (nested : ∀j<m,B j⊆B (j+1))
    (core : FiniteOver (Gen S b) (Gen S (B m))) :
    jumps (fun j=>Gen S (B j)) m≤b.length := by
  have grow (i : Nat) (p : i≤m) : B i⊆B m := by
    suffices h : ∀n:Nat,i≤n→n≤m→B i⊆B n from h m p (Nat.le_refl _)
    intro n
    induction n with
    | zero => intro hi _;rw [show i=0 by omega];exact List.Subset.refl _
    | succ n ih =>
      intro hi hn
      by_cases eq : i=n+1
      · rw [eq];exact List.Subset.refl _
      · exact List.Subset.trans (ih (by omega) (by omega)) (nested n hn)
  have sc := drift (fun j=>Gen S (B j)) (m:=m) (Gen.base S (B m))
    (fun j a=>Gen.down (Below.self _) (grow j a)) (fun _ _=>Gen.base _ _)
    (fun j e=>Gen.down (Below.self _) (nested j e))
    (fun _ _=>adjunction_gap (Gen.base _ _) _ (Gen.sub _ _))
    (core.lift (Gen.down (Gen.sub S _) (List.Subset.refl _)))
  obtain ⟨_,e,_⟩ := sc
  omega

end
end Aperture101.Drift

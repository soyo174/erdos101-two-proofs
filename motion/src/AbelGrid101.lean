import AbelSupport101

/-! Excluding small step order from a synchronized grid over an arbitrary
abelian group.  'node' need not be injective on its 2D domain. -/
namespace Array101.Abel
open Lean.Grind Classical Aperture101 Aperture101.Variation Array101.Law
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
variable {g f : E → K} {y : V → K} {G : Type} [IntModule G]
  {L M N : E → G} {p q h : G} {k : Nat}

structure Code (t : List E) (r : Row V E) (L M N : E → G) : Prop where
  row : ∀ e ∈ t, ∀ e' ∈ t, r.A e = r.A e' ↔ L e = L e'
  col : ∀ e ∈ t, ∀ e' ∈ t, r.B e = r.B e' ↔ M e = M e'
  dia : ∀ e ∈ t, ∀ e' ∈ t, r.C e = r.C e' ↔ N e = N e'
  add : ∀ e ∈ t, L e + M e = N e

structure Grid (t : List E) (L M : E → G) (p q h : G) (k : Nat) where
  node : Nat → Nat → E
  valid : ∀ i j, i < k → j < k → node i j ∈ t
  row : ∀ i j, i < k → j < k → L (node i j) = p + i • h
  col : ∀ i j, i < k → j < k → M (node i j) = q + j • h

variable (P : Grid t L M p q h k)

theorem Code.matchC (c : Code t r L M N) {e e' : E} (he : e ∈ t) (he' : e' ∈ t) :
    r.C e = r.C e' ↔ L e + M e = L e' + M e' := by
  rw [c.add e he,c.add e' he',c.dia e he e' he']

private theorem roll {m : Nat} (hz : m • h = 0) (i u v : Nat)
    (hi : i < m) (hu : u < m) (hv : v < m) :
    ∃ j < m, (i+j) • h = (u+v) • h := by
  by_cases small : u + v < i
  · refine ⟨u+v+m-i,by omega,?_⟩
    rw [show i+(u+v+m-i) = u+v+m by omega,add_nsmul _ m,hz,add_zero]
  by_cases tall : i+m ≤ u+v
  · refine ⟨u+v-(i+m),by omega,?_⟩
    conv => rhs; rw [show u+v = i+(u+v-(i+m))+m by omega,add_nsmul _ m,hz,add_zero]
  exact ⟨u+v-i,by omega,by rw [show i+(u+v-i) = u+v by omega]⟩

def Grid.deck (P : Grid t L M p q h k) (m : Nat) : List E :=
  (List.range m).flatMap fun i => (List.range m).map fun j => P.node i j

theorem Grid.mem {m : Nat} {e : E} : e ∈ P.deck m ↔
    ∃ i < m, ∃ j < m, P.node i j = e := by simp [deck]

theorem Grid.diagonal (c : Code t r L M N) (i j : Nat) (hi : i < k) (hj : j < k) :
    N (P.node i j) = (p+q) + (i+j) • h := by
  rw [← c.add _ (P.valid _ _ hi hj),P.row _ _ hi hj,P.col _ _ hi hj,add_nsmul]
  grind

theorem Grid.latin (c : Code t r L M N) {m : Nat} (sm : m ≤ k)
    (hz : m • h = 0) : Complete (P.deck m) r := by
  intro e he e' he'
  obtain ⟨i,hi,j,hj,rfl⟩ := P.mem.mp he
  obtain ⟨u,hu,v,hv,rfl⟩ := P.mem.mp he'
  obtain ⟨w,hw,eq⟩ := roll hz i u v hi hu hv
  refine ⟨P.node i w,P.mem.mpr ⟨i,hi,w,hw,rfl⟩,?_,?_⟩
  · apply (c.row _ (P.valid i w (by omega) (by omega)) _ (P.valid i j (by omega) (by omega))).mpr
    rw [P.row _ _ (by omega) (by omega),P.row _ _ (by omega) (by omega)]
  · apply (c.dia _ (P.valid i w (by omega) (by omega)) _ (P.valid u v (by omega) (by omega))).mpr
    rw [P.diagonal c _ _ (by omega) (by omega),P.diagonal c _ _ (by omega) (by omega),eq]

include P

theorem Grid.noPeriod (c : Code t r L M N) (nz : h ≠ 0)
    (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f)
    (m : Nat) (pos : 0 < m) (sm : m ≤ k) : m • h ≠ 0 := by
  intro hz
  have wide : 1 < m := by
    by_cases e : m = 1
    · rw [e,one_nsmul] at hz
      exact False.elim (nz hz)
    omega
  have ne : P.deck m ≠ [] := by
    have p := P.mem.mpr ⟨0,pos,0,pos,rfl⟩
    intro kk
    rw [kk] at p
    contradiction
  have sub : ∀ e ∈ P.deck m, e ∈ t := by
    intro e he
    obtain ⟨i,hi,j,hj,rfl⟩ := P.mem.mp he
    exact P.valid _ _ (by omega) (by omega)
  obtain ⟨e,he,solo⟩ := solitary ne sub (P.latin c sm hz) gap lit sharp
  obtain ⟨i,hi,j,hj,rfl⟩ := P.mem.mp he
  have same : ∀ u < m, P.node u j = P.node i j := by
    intro u hu
    apply solo _ (P.mem.mpr ⟨u,hu,j,hj,rfl⟩)
    apply (c.col _ (P.valid u j (by omega) (by omega)) _ (P.valid i j (by omega) (by omega))).mpr
    rw [P.col _ _ (by omega) (by omega),P.col _ _ (by omega) (by omega)]
  have eq := congrArg L ((same 1 wide).trans (same 0 pos).symm)
  rw [P.row _ _ (by omega) (by omega),P.row _ _ (by omega) (by omega),
    one_nsmul,zero_nsmul,add_right_inj] at eq
  exact nz eq

theorem Grid.spaced (c : Code t r L M N) (nz : h ≠ 0)
    (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f)
    {i j : Nat} (lo : i ≤ j + k) (hi : j ≤ i + k)
    (eq : i • h = j • h) : i = j := by
  have sep : ∀ a b : Nat, a < b → b ≤ a + k → a • h ≠ b • h := by
    intro a b ab ba eq'
    have e : (b-a) • h + a • h = 0 + a • h := by
      rw [← add_nsmul,Nat.sub_add_cancel (by omega),zero_add,eq']
    exact P.noPeriod c nz gap lit sharp (b-a) (by omega) (by omega) ((add_left_inj _).mp e)
  by_cases sm : i < j
  · exact False.elim (sep i j sm hi eq)
  by_cases lg : j < i
  · exact False.elim (sep j i lg lo eq.symm)
  omega

theorem Grid.axes (c : Code t r L M N) (nz : h ≠ 0)
    (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f) (room : 1 < k) :
    (∀ i < k, ∀ j < k, r.A (P.node i 0) = r.A (P.node j 0) → i = j) ∧
    (∀ i < k, ∀ j < k, r.B (P.node 0 i) = r.B (P.node 0 j) → i = j) ∧
    (∀ i, 1 ≤ i → i ≤ k → ∀ j, 1 ≤ j → j ≤ k →
      r.C (P.node (i-1) 1) = r.C (P.node (j-1) 1) → i = j) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj eq
    have e := (c.row _ (P.valid i 0 hi (by omega)) _ (P.valid j 0 hj (by omega))).mp eq
    rw [P.row _ _ hi (by omega),P.row _ _ hj (by omega),add_right_inj] at e
    exact P.spaced c nz gap lit sharp (by omega) (by omega) e
  · intro i hi j hj eq
    have e := (c.col _ (P.valid 0 i (by omega) hi) _ (P.valid 0 j (by omega) hj)).mp eq
    rw [P.col _ _ (by omega) hi,P.col _ _ (by omega) hj,add_right_inj] at e
    exact P.spaced c nz gap lit sharp (by omega) (by omega) e
  · intro i pi hi j pj hj eq
    have e := (c.dia _ (P.valid (i-1) 1 (by omega) room) _ (P.valid (j-1) 1 (by omega) room)).mp eq
    rw [P.diagonal c _ _ (by omega) room,P.diagonal c _ _ (by omega) room,
      Nat.sub_add_cancel pi,Nat.sub_add_cancel pj,add_right_inj] at e
    exact P.spaced c nz gap lit sharp (by omega) (by omega) e

end
end Array101.Abel

#print axioms Array101.Abel.Grid.noPeriod
#print axioms Array101.Abel.Grid.spaced
#print axioms Array101.Abel.Grid.axes
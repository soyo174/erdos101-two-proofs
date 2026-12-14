import PalmOctagon101
import ApertureMinima101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}

def cb (A : Ultra) (x : K) := mk A (fun _ => x)

def lift (A : Ultra) (w : Nat → Axis → K) (i : Axis) := mk A (fun n => w n i)

omit [Field K] in
theorem lift_vars (A : Ultra) (a b c : Nat → K) :
    vars (mk A a) (mk A b) (mk A c) = lift A (fun n => vars (a n) (b n) (c n)) := by
  funext i
  cases i <;> rfl

theorem Form.up (p : Form K) (A : Ultra) (w : Nat → Axis → K) :
    p.eval (scalar (cb A)) (lift A w) = mk A (fun n => p.eval (scalar id) (w n)) := by
  induction p with
  | lit _ | var _ => rfl
  | sub f g u v | mul f g u v => rw [eval,u,v];rfl

theorem Form.upStep (p : Form K) (A : Ultra) (u v : Nat → Axis → K) (i : Axis) :
    p.step (scalar (cb A)) (lift A u) (lift A v) i =
    mk A (fun n => p.step (scalar id) (u n) (v n) i) := by
  induction p with
  | lit _ => rfl
  | var j =>
    by_cases q : i=j
    · simp only [step,if_pos q];rfl
    simp only [step,if_neg q];rfl
  | sub f g h k => rw [step,h,k];rfl
  | mul f g h k => rw [step,h,k,f.up,g.up];rfl

theorem cloud_zero (A : Ultra) {a b c : Nat → K}
    (h : ∀ n, p.eqn id (a n) (b n) (c n) = 0) :
    p.eqn (cb A) (mk A a) (mk A b) (mk A c) = 0 := by
  unfold Form.eqn
  rw [lift_vars,p.up]
  exact right A _ (fun _ => 0) h

omit [Field K] in
theorem cloud_ne (A : Ultra) {a b : Nat → K} (h : ∀ n, a n ≠ b n) :
    mk A a ≠ mk A b := by
  intro he
  obtain ⟨n,hn⟩ := Ultra.exists_at ((agree_iff A _ _).mp he)
  exact h n hn

def tower (A : Ultra) (Z : Nat → Grid K) : Grid (Cloud A K) :=
  ⟨mk A (fun n => (Z n).o),mk A (fun n => (Z n).i),
   mk A (fun n => (Z n).j),mk A (fun n => (Z n).t)⟩

theorem cloud_roots (A : Ultra) {a b c d : Nat → K} {Z : Nat → Grid K}
    (h : ∀ n, Roots p id (a n) (b n) (c n) (d n) (Z n)) :
    Roots p (cb A) (mk A a) (mk A b) (mk A c) (mk A d) (tower A Z) :=
  ⟨cloud_zero A (fun n => (h n).o),cloud_zero A (fun n => (h n).i),
   cloud_zero A (fun n => (h n).j),cloud_zero A (fun n => (h n).t)⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem cb_fixed (A : Ultra) : Fixed (reduction A K) (cb A) :=
  fun x => ⟨_,rfl,Follows.fixed A x⟩

theorem convergent {X : Nat → K} (h : (reduction A K).good (mk A X) x) :
    Follows A X x := by
  obtain ⟨Y,eq,p⟩ := h
  intro d dp
  apply A.more (A.both (p d dp) ((agree_iff A _ _).mp eq))
  intro i hi
  rw [← hi.2]
  exact hi.1

theorem tiny_close (A : Ultra) (cp : Supremum K) {X : Nat → K}
    (h : ∀ n, Box (tiny K n) (X n - x)) :
    (reduction A K).good (mk A X) x := by
  refine ⟨_,rfl,?_⟩
  intro t tp
  apply A.more (tiny_follows (A:=A) cp t tp)
  intro i u
  exact (h i).widen (by unfold Box at u;grind)

def Near (δ a b c d : K) (Z : Grid K) (x y z : K) :=
  Box δ (a-x) ∧ Box δ (b-x) ∧ Box δ (c-y) ∧ Box δ (d-y) ∧
  Box δ (Z.o-z) ∧ Box δ (Z.i-z) ∧ Box δ (Z.j-z) ∧ Box δ (Z.t-z)

theorem cloud_place (A : Ultra) (cp : Supremum K)
    {a b c d : Nat → K} {Z : Nat → Grid K}
    (h : ∀ n, Near (tiny K n) (a n) (b n) (c n) (d n) (Z n) x y z) :
    Place (reduction A K) (mk A a) (mk A b) (mk A c) (mk A d) (tower A Z) x y z :=
  ⟨tiny_close A cp (fun n => (h n).1),tiny_close A cp (fun n => (h n).2.1),
   tiny_close A cp (fun n => (h n).2.2.1),tiny_close A cp (fun n => (h n).2.2.2.1),
   tiny_close A cp (fun n => (h n).2.2.2.2.1),tiny_close A cp (fun n => (h n).2.2.2.2.2.1),
   tiny_close A cp (fun n => (h n).2.2.2.2.2.2.1),tiny_close A cp (fun n => (h n).2.2.2.2.2.2.2)⟩

structure Net8 (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K
  Z : Grid K

def Net8.traces (r : Net8 K) (p : Form K) (δ x y z : K) :=
  Near δ r.a r.b r.c r.d r.Z x y z ∧ Near δ r.e r.f r.g r.h r.Z x y z ∧
  Roots p id r.a r.b r.c r.d r.Z ∧ Roots p id r.e r.f r.g r.h r.Z ∧
  r.a ≠ r.b ∧ r.c ≠ r.d ∧ r.b ≠ r.f

theorem Form.rigid (cp : Supremum K)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (ht : p.twist x y z ≠ 0) : ∃ δ : K, 0<δ ∧ ∀ r : Net8 K, ¬r.traces p δ x y z := by
  apply Classical.byContradiction
  intro no
  have h (n : Nat) : ∃ r : Net8 K, r.traces p (tiny K n) x y z :=
    Classical.byContradiction fun h => no ⟨_,tiny_pos K n,fun r g => h ⟨r,g⟩⟩
  let r := fun n => choose (h n)
  have ok (n : Nat) : (r n).traces p (tiny K n) x y z := choose_spec (h n)
  have l := cloud_place free cp (a:=fun n => (r n).a) (b:=fun n => (r n).b)
    (c:=fun n => (r n).c) (d:=fun n => (r n).d) (Z:=fun n => (r n).Z) (x:=x) (y:=y) (z:=z)
    (fun n => (ok n).1)
  have m := cloud_place free cp (a:=fun n => (r n).e) (b:=fun n => (r n).f)
    (c:=fun n => (r n).g) (d:=fun n => (r n).h) (Z:=fun n => (r n).Z) (x:=x) (y:=y) (z:=z)
    (fun n => (ok n).2.1)
  exact ht (octagon l m (cb_fixed free)
    (cloud_roots free (fun n => (ok n).2.2.1))
    (cloud_roots free (fun n => (ok n).2.2.2.1))
    hx hy hz (cloud_ne free (fun n => (ok n).2.2.2.2.1))
    (cloud_ne free (fun n => (ok n).2.2.2.2.2.1))
    (cloud_ne free (fun n => (ok n).2.2.2.2.2.2)))

end
end Array101.Bend
#print axioms Array101.Bend.Form.rigid

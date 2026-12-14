import PalmCloud101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {u v : Axis → K} {a b : Nat → Axis → K} {δ ε : K}

def Tube (δ : K) (u v : Axis → K) := ∀i, Box δ (v i-u i)
def Sign (x y : K) := (0<x ∧ 0<y) ∨ (x<0 ∧ y<0)
def SignAt (p : Form K) (u : Axis → K) (δ : K) (i : Axis) :=
  ∀ a b, Tube δ u a → Tube δ u b →
    Sign (p.step (scalar id) a b i) (p.step (scalar id) u u i)

def Clear (p : Form K) (u : Axis → K) (δ : K) := ∀i, SignAt p u δ i

theorem Tube.widen (h : Tube ε u v) (le : ε ≤ δ) : Tube δ u v :=
  fun i => (h i).widen le

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Tube.vars {r s t : K} (a : Box δ (r-x)) (b : Box δ (s-y)) (c : Box δ (t-z)) :
    Tube δ (vars x y z) (vars r s t) := by
  intro i
  cases i
  · exact a
  · exact b
  · exact c

theorem Tube.self (pos : 0 < δ) : Tube δ u u := by
  intro i;unfold Box;grind

theorem Clear.small (w : Clear p u δ) (le : ε ≤ δ) :
    Clear p u ε := fun i _ _ a b => w i _ _ (a.widen le) (b.widen le)

theorem Sign.ne (h : Sign x y) : x≠0 := by unfold Sign at h;grind

theorem Sign.trans (h : Sign x z) (g : Sign y z) : Sign x y := by
  unfold Sign at *;grind

theorem Form.cont (f : Form K) (h : ∀i,Follows A (fun n => a n i) (u i)) :
    Follows A (fun n => f.eval (scalar id) (a n)) (f.eval (scalar id) u) := by
  apply convergent
  rw [← f.up]
  exact (cb_fixed A).sync.eval f (fun i => ⟨_,rfl,h i⟩)

theorem Form.cont_step (f : Form K) (h : ∀i,Follows A (fun n => a n i) (u i))
    (g : ∀i,Follows A (fun n => b n i) (v i)) (i : Axis) :
    Follows A (fun n => f.step (scalar id) (a n) (b n) i) (f.step (scalar id) u v i) := by
  apply convergent
  rw [← f.upStep]
  exact (cb_fixed A).sync.step f (fun i => ⟨_,rfl,h i⟩) (fun i => ⟨_,rfl,g i⟩) _

theorem preserves {X : Nat → K} (h : Follows A X x) (ne : x ≠ 0) :
    A.p (fun n => Sign (X n) x) := by
  by_cases pos : 0<x
  · exact A.more (compare_steps (Follows.fixed A 0) h pos) (fun _ w => .inl ⟨w,pos⟩)
  have neg : x<0 := by grind
  exact A.more (compare_steps h (Follows.fixed A 0) neg) (fun _ w => .inr ⟨w,neg⟩)

theorem Form.signAt (cp : Supremum K) (i : Axis)
    (ne : p.step (scalar id) u u i ≠ 0) : ∃ δ, 0<δ ∧ SignAt p u δ i := by
  apply Classical.byContradiction
  intro no
  have h (n : Nat) : ∃ v : (Axis→K) × (Axis→K), Tube (tiny K n) u v.1 ∧ Tube (tiny K n) u v.2 ∧
      ¬ Sign (p.step (scalar id) v.1 v.2 i) (p.step (scalar id) u u i) :=
    Classical.byContradiction fun h => no ⟨_,tiny_pos K n,fun a b e f =>
      Classical.byContradiction fun l => h ⟨(a,b),e,f,l⟩⟩
  let a := fun n => (choose (h n)).1
  let b := fun n => (choose (h n)).2
  have w (j : Axis) : Follows free (fun n => a n j) (u j) :=
    convergent (tiny_close free cp (fun n => (choose_spec (h n)).1 j))
  have k (j : Axis) : Follows free (fun n => b n j) (u j) :=
    convergent (tiny_close free cp (fun n => (choose_spec (h n)).2.1 j))
  obtain ⟨n,t⟩ := Ultra.exists_at (preserves (p.cont_step w k i) ne)
  exact (choose_spec (h n)).2.2 t

theorem Form.clear (cp : Supremum K)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0) :
    ∃ δ, 0<δ ∧ Clear p (vars x y z) δ := by
  obtain ⟨u,pu,hu⟩ := signAt cp .x hx
  obtain ⟨v,pv,hv⟩ := signAt cp .y hy
  obtain ⟨w,pw,hw⟩ := signAt cp .z hz
  obtain ⟨ε,pe,eu,ev⟩ := small pu pv
  obtain ⟨δ,pd,de,dw⟩ := small pe pw
  refine ⟨δ,pd,?_⟩
  intro i a b l r
  cases i
  · exact hu a b (l.widen (by grind)) (r.widen (by grind))
  · exact hv a b (l.widen (by grind)) (r.widen (by grind))
  · exact hw a b (l.widen dw) (r.widen dw)

end
end Array101.Bend
#print axioms Array101.Bend.Form.clear

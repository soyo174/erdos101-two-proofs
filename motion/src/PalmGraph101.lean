import PalmIVT101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Aperture101.Sundial
variable {a b c d e f δ ε : K}

variable {i j : Axis} {u v : Axis → K} {G : K → Axis → K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Form.arc (p : Form K) (diff : i ≠ j)
    (same : ∀ k, k≠i → k≠j → u k=v k)
    (l : p.eval (scalar id) u=0) (r : p.eval (scalar id) v=0) :
    (v i-u i)*p.step (scalar id) u v i+(v j-u j)*p.step (scalar id) u v j=0 := by
  have q := p.cut id u v
  rw [l,r] at q
  cases i <;> cases j <;> first | contradiction | grind

theorem Clear.unique {r : Axis → K} (h : Clear p r δ)
    (s : Tube δ r u) (t : Tube δ r v)
    (same : ∀ k, k≠i → u k=v k)
    (l : p.eval (scalar id) u=0) (w : p.eval (scalar id) v=0) : u i = v i := by
  have q := p.cut id u v
  rw [l,w] at q
  have nz := (h i _ _ s t).ne
  cases i <;> grind

theorem box_limit {s : Nat → K} (cp : Supremum K) (h : A.p (fun n => Box δ (s n-x))) :
    ∃ v, Follows A s v ∧ Box δ (v-x) := by
  obtain ⟨r,hr⟩ := bounded cp h
  have q := approaching hr (Follows.fixed A x)
  rw [show (fun n => s n-x+x) = s by funext;grind] at q
  have t := compare_limit hr (Follows.fixed A δ) (A.more h (fun _ w => w.2))
  have w := compare_limit (Follows.fixed A (-δ)) hr (A.more h (fun _ w => w.1))
  exact ⟨_,q,by unfold Box;grind⟩

theorem tube_limit {s : Nat → Axis → K} (cp : Supremum K)
    (h : A.p (fun n => Tube δ u (s n))) :
    ∃ v, Tube δ u v ∧ ∀ i, Follows A (fun n => s n i) (v i) := by
  have f (i : Axis) := box_limit (s:=fun n => s n i) (x:=u i) cp (A.more h (fun _ w => w i))
  exact ⟨fun i => choose (f i),fun i => (choose_spec (f i)).2,fun i => (choose_spec (f i)).1⟩

structure Arc (p : Form K) (G : K → Axis → K) (a b δ : K) (u : Axis → K) (i j : Axis) : Prop where
  diff : i ≠ j
  param : ∀ t, G t i = t
  const : ∀ t k, k≠i → k≠j → G t k = G a k
  clear : Clear p u δ
  localAt : ∀ t, Interior a b t → Tube δ u (G t) ∧ p.eval (scalar id) (G t) = 0

variable (h : Arc p G a b δ u i j)
include h

theorem Arc.smooth (cp : Supremum K) (ha : Interior a b x)
    {X : Nat → K} (c : Follows A X x) : ∀ k, Follows A (fun n => G (X n) k) (G x k) := by
  have live := A.more (lives c ha) (fun n w => h.localAt (X n) w)
  obtain ⟨v,t,r⟩ := tube_limit (s:=fun n => G (X n)) cp (A.more live (fun _ w => w.1))
  have pz := p.cont r
  have pv : p.eval (scalar id) v=0 := same_limit pz (Follows.fixed A 0)
    ((agree_iff A _ _).mpr (A.more live (fun _ w => w.2)))
  have all (k : Axis) (ne : k≠j) : v k = G x k := by
    by_cases eq : k=i
    · subst k
      rw [h.param]
      exact same_limit (r i) c (right A _ _ (fun _ => h.param _))
    exact same_limit (r k) (Follows.fixed A (G x k)) (right A _ _ (fun _ =>
      (h.const _ k eq ne).trans (h.const x k eq ne).symm))
  obtain ⟨tube,root⟩ := h.localAt x ha
  have hj := h.clear.unique t tube all pv root
  intro k
  by_cases ne : k=j
  · subst k;rw [← hj];exact r j
  rw [← all k ne]
  exact r k

theorem Arc.rate (cp : Supremum K) (ha : Interior a b x) :
    Grad A (fun t => G t j) x
      (slope (p.step (scalar id) (G x) (G x) i) (p.step (scalar id) (G x) (G x) j)) := by
  intro X c
  have r := h.smooth cp ha c
  have w : ∀k,Follows A (fun (_:Nat) => G x k) (G x k) := fun k => Follows.fixed A (G x k)
  have q := p.cont_step (a:=fun _ => G x) w r i
  have m := p.cont_step (a:=fun _ => G x) w r j
  obtain ⟨tube,root⟩ := h.localAt x ha
  have nz := (h.clear j _ _ tube tube).ne
  refine ⟨_,((Follows.fixed A 0).sub q).prod (m.inv nz),
    A.more (A.both (lives c ha) (stays m nz)) ?_⟩
  intro n hn
  have l := p.arc h.diff (fun k e f => (h.const _ k e f).trans (h.const _ k e f).symm)
    root (h.localAt _ hn.1).2
  rw [h.param,h.param] at l
  have s := first hn.2 l
  unfold slope at s;grind

end
end Array101.Bend
#print axioms Array101.Bend.Arc.rate

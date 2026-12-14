import ApertureSweep101
/- Transport at one marked crossing via a third label role. -/
namespace Aperture101.Burst
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}

variable {R T : K}

structure AtMark (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (R : K) (H : Nat) (e : Quad V) : Prop where
  graph : FrameGraph s t (point x y)
  shines : Shines t x y Z
  gap : Gap dots t x
  box : ∀i∈s, Box R (x i)
  size : 1≤R
  cost : 1≤H
  mark : e∈t
  clean : good s t x y Z H e

def beam (t : List (Quad V)) (Z : Quad V→K×K) (e : Quad V) (i : V) (σ r : K) :=
  segment (pencil t i) (fun f=>σ*(Z f).1) (σ*(Z e).1) (σ*(Z e).1+r)

def sweepCount (t : List (Quad V)) (Z : Quad V→K×K) (e : Quad V) (i : V) (σ r : K) :=
  (beam t Z e i σ r).length

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem on_beam :
    f∈beam t Z e i σ r ↔ f∈pencil t i ∧ σ*(Z e).1≤σ*(Z f).1 ∧ σ*(Z f).1≤σ*(Z e).1+r := mem

theorem beam_mono (nd : t.Nodup) (tZ : Quad V→K×K) (e : Quad V) (i : V)
    (σ : K) (h : r≤u) :
    sweepCount t tZ e i σ r ≤ sweepCount t tZ e i σ u := by
  apply (cell (cell nd)).length_le_of_subset
  intro f hf
  obtain ⟨p,q,a⟩ := on_beam.mp hf
  exact on_beam.mpr ⟨p,q,by grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cross_eq {k : V} (ei : y i=(Z e).1*x i+(Z e).2)
    (fi : y i=(Z f).1*x i+(Z f).2) (ek : y k=(Z e).1*x k+(Z e).2)
    (fj : y j=(Z f).1*x j+(Z f).2) (apart : x j-x k≠0) :
    (cross x y k j-(Z e).1)*(x j-x k)=((Z f).1-(Z e).1)*(x j-x i) := by
  have q : (x j-x k)⁻¹*(x j-x k)=1 := by grind
  unfold cross;grind

def Travel (a b T : K) :=
  (0<b ∧ 0≤a ∧ a≤T*b) ∨ (b<0 ∧ a≤0 ∧ T*b≤a)

theorem cancel {α β γ : K} (p : 0<γ) (m : α*γ≤β*γ) : α≤β := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_lt_mul_of_pos_right (show β<α by grind) p
  grind

theorem travel_le {g h α β : K} (v : Travel α β T)
    (eq : h*β=g*α) (lo : 0≤g) (hi : g≤r) : 0≤h ∧ h≤T*r := by
  rcases v with ⟨p,n,q⟩|⟨p,n,q⟩
  · have c := OrderedRing.mul_nonneg lo n
    have t := OrderedRing.mul_le_mul_of_nonneg_right hi n
    have w := OrderedRing.mul_le_mul_of_nonneg_left q (Std.le_trans lo hi)
    exact ⟨by apply cancel p;grind,
      by apply cancel p;grind⟩
  · have z : 0< -β := by grind
    have c := OrderedRing.mul_nonneg lo (show 0≤-α by grind)
    have d := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0≤-α by grind)
    have w := OrderedRing.mul_le_mul_of_nonneg_left (show -α≤T*(-β) by grind) (Std.le_trans lo hi)
    exact ⟨by apply cancel z;grind,
      by apply cancel z;grind⟩


theorem AtMark.relay (top : AtMark s t x y Z R H e) {k : V} (ei : attends e i)
    (ek : attends e k) (J : Quad V→V) (α : K)
    (j : ∀g∈t, attends g (J g))
    (plan : ∀g∈t, x (J g)≠x i ∧ Travel (α*(x (J g)-x i)) (x (J g)-x k) T)
    (st : Sign (α*σ)) (r : K) :
    sweepCount t Z e i σ r ≤ H*sweepCount t Z e k (α*σ) (T*r) := by
  refine Nat.le_trans ?_ (top.clean k ek _ st (α*σ*(Z e).1+T*r))
  refine fit (f:=J) (cell (cell top.graph.nd)) ?_ ?_
  · intro f hf
    obtain ⟨q,p,w⟩ := on_beam.mp hf
    obtain ⟨ft,fi⟩ := mem.mp q
    have via := j _ ft
    have tv := (plan f ft).2
    have nz : x (J f)-x k≠0 := by unfold Travel at tv;grind
    have sh := top.shines
    have eq := cross_eq (sh _ top.mark i ei) (sh _ ft i fi) (sh _ top.mark k ek)
      (sh _ ft _ via) nz
    have eq' : (α*σ*cross x y k (J f)-α*σ*(Z e).1)*(x (J f)-x k)=
        (σ*(Z f).1-σ*(Z e).1)*(α*(x (J f)-x i)) := by
      have w := congrArg (fun t=>α*σ*t) eq
      grind
    have z := travel_le tv eq' (r:=r) (by grind) (by grind)
    exact mem.mpr ⟨incident_mem top.graph ft via,by grind,by grind⟩
  · intro f hf g hg eq
    obtain ⟨ft,fi⟩ := mem.mp (on_beam.mp hf).1
    obtain ⟨gt,gi⟩ := mem.mp (on_beam.mp hg).1
    have v : i≠J f := fun c=>(plan f ft).1 (by rw [c.symm])
    exact two_labels top.graph top.shines top.gap ft gt fi gi (j _ ft)
      (by rw [eq];exact j _ gt) v

end
end Aperture101.Burst

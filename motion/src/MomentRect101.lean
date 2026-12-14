import MomentInterior101
import RectLeaf101

/-! Optional consumer of the independently checked rectangle module. -/

open MeasureTheory Set Filter Topology Rect101 Rect101.Shift
open scoped BoundedContinuousFunction
noncomputable section

namespace Mom101

abbrev area (Q : Set Pt) : Measure Pt := volume.restrict Q

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {Q Ω : Set Pt} {C W H : ℝ}

structure Chart (Q : Set Pt) (F : ℕ → Law (area Q) X) (L : Law (area Q) X) : Prop where
  bounds : ∀ f, ∃ B : ℝ, (∀ j, Bdd (area Q) B ((F j).pick f)) ∧ Bdd (area Q) B (L.pick f)
  weak : ∀ f, ∀ r : Pt →ᵇ ℝ, Tendsto (fun j => ∫ z, r z * (F j).pick f z ∂area Q)
      atTop (𝓝 (∫ z, r z * L.pick f z ∂area Q))

structure Realization (Ω Q : Set Pt) (R : Frame X)
    (F : ℕ → Law (area Q) X) (L : Law (area Q) X) (C : ℝ) (f : Test X) where
  load : ℕ → Rough Ω C
  source : Vanish load
  x : ∀ j, (load j).X =ᵐ[area Q] (F j).pick (R.u * f)
  y : ∀ j, (load j).Y =ᵐ[area Q] (F j).pick (R.v * f)
  bx : ∀ᵐ z ∂area Q, |L.pick (R.u * f) z| ≤ C
  byy : ∀ᵐ z ∂area Q, |L.pick (R.v * f) z| ≤ C

variable {F : ℕ → Law (area Q) X} {L : Law (area Q) X}
  {R : Frame X} {f g : Test X}

/-- Consume the quantitative endpoint and discrepancy bounds of a leaf
representation, not a distributional compactness hypothesis. -/
def Realization.ofLeaf (op : IsOpen Ω) (D : ℕ → Leaf Ω C)
    (e : Tendsto (fun j => (D j).loss) atTop (𝓝 0))
    (t : Tendsto (fun j => (D j).tips) atTop (𝓝 0))
    (x : ∀ j, (D j).X =ᵐ[area Q] (F j).pick (R.u * f))
    (y : ∀ j, (D j).Y =ᵐ[area Q] (F j).pick (R.v * f))
    (bx : ∀ᵐ z ∂area Q, |L.pick (R.u * f) z| ≤ C)
    (byy : ∀ᵐ z ∂area Q, |L.pick (R.v * f) z| ≤ C) :
    Realization Ω Q R F L C f :=
  ⟨fun j => (D j).field, leaf_bound (F := D) op e t, x, y, bx, byy⟩

theorem Chart.scalar (a : Chart Q F L) (c : IsCompact Q)
    (u : ℕ → Fn) (t : Test X) (h : ∀ j, u j =ᵐ[area Q] (F j).pick t) :
    ScalarWeak Q u (L.pick t) := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using c.measure_lt_top (μ := volume)⟩
  intro w hw
  obtain ⟨_,b,d⟩ := a.bounds t
  refine (weak_l1 b d (a.weak t) hw).congr fun j => integral_congr_ae ?_
  filter_upwards [h j] with z hz
  rw [hz]

theorem Chart.pair (a : Chart Q F L) (c : IsCompact Q)
    (P : Realization Ω Q R F L C f) :
    WeakPair Q P.load (L.pick (R.u * f)) (L.pick (R.v * f)) := by
  obtain ⟨_,_,x⟩ := a.bounds (R.u*f)
  obtain ⟨_,_,y⟩ := a.bounds (R.v*f)
  exact ⟨a.scalar c _ _ P.x, a.scalar c _ _ P.y, x.meas, y.meas, P.bx, P.byy⟩

/-- A common bound is only requested for the two tests being considered.
Neither the original currents nor their limits have to be continuous. -/
structure Rectangle (Ω Q : Set Pt) (R : Frame X)
    (F : ℕ → Law (area Q) X) (L : Law (area Q) X) (W H : ℝ) : Prop
    extends Chart Q F L where
  hw : 0 ≤ W
  hh : 0 ≤ H
  op : IsOpen Ω
  inside : rect W H ⊆ Ω
  cq : IsCompact Q
  sub : Q ⊆ interior (rect W H)
  full : ∀ᵐ z ∂area Q, z ∈ interior Q
  nq : (interior Q)ᶜ.Nonempty
  models : ∀ f g, ∃ C : ℝ, 0 ≤ C ∧ Nonempty (Realization Ω Q R F L C f) ∧
    Nonempty (Realization Ω Q R F L C g)

theorem Rectangle.det (a : Rectangle Ω Q R F L W H) : Law.DivCurl R F L := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using a.cq.measure_lt_top (μ := volume)⟩
  apply Law.interior isOpen_interior a.nq a.full R a.bounds
  intro f g w sw bw lw
  obtain ⟨C,hc,⟨P⟩,⟨S⟩⟩ := a.models f g
  obtain ⟨K,hk,lip⟩ := lw (4*(C+1))
  have lk : Lip K w := fun x y => by simpa only [dist_eq_norm] using lip x y
  have bd : ∀ z ∈ Q, |w z| ≤ K := fun z _ => (bw z).trans (by linarith)
  have r := rough_div_curl a.hw a.hh hc hk a.op a.inside a.cq a.sub sw lk bd
    P.source S.source (a.pair a.cq P) (a.pair a.cq S)
  refine r.congr fun j => integral_congr_ae ?_
  filter_upwards [P.x j,P.y j,S.x j,S.y j] with z hx hy hu hv
  simp only [hx,hy,hu,hv]

variable [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem Rectangle.strong (a : Rectangle Ω Q R F L W H)
    (ha : ∀ᵐ z ∂area Q, ∀ᵐ p ∂(L.atZ z).prod (L.atZ z), R.det p ≠ 0)
    {A : Test X → Prop} (one : A 1) (u : ∀ f, A f → A (R.u*f)) (v : ∀ f, A f → A (R.v*f))
    (marginal : ∀ f, A f → Tendsto (fun j => ∫ z in Q, ‖(F j).pick f z - L.pick f z‖)
      atTop (𝓝 0)) (f : Test X) :
    Tendsto (fun j => ∫ z in Q, ((F j).pick f z - L.pick f z)^2) atTop (𝓝 0) := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using a.cq.measure_lt_top (μ := volume)⟩
  exact Law.projected R a.det ha a.bounds a.weak one u v marginal f

theorem Rectangle.recovered [LocallyCompactSpace X] (a : Rectangle Ω Q R F L W H)
    (x : Test X) (transverse : ∀ i j, x i ≠ x j → R.det (i,j) ≠ 0)
    (diffuse : ∀ᵐ z ∂area Q, ∀ t : ℝ, L.atZ z {i | x i = t} = 0)
    {A : Test X → Prop} (one : A 1) (u : ∀ f, A f → A (R.u*f)) (v : ∀ f, A f → A (R.v*f))
    (marginal : ∀ f, A f → Tendsto (fun j => ∫ z in Q, ‖(F j).pick f z - L.pick f z‖)
      atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂area Q, ∀ f : Test X,
      Tendsto (fun j => (F (s j)).pick f z) atTop (𝓝 (L.pick f z)) := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using a.cq.measure_lt_top (μ := volume)⟩
  have ha := diffuse.mono fun z hz => R.off_diag (L.atZ z) x hz transverse
  exact Law.ae_weak a.bounds (a.strong ha one u v marginal)

end Mom101


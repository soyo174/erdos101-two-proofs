import MomentEndpoint101
import MomentDisintegrate101

/-! No initial candidate limit law. -/

open MeasureTheory Set Filter Topology Rect101 Rect101.Shift
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  {Q Ω : Set Pt} {B C W H : ℝ}
  {K : ℕ → Pt → Measure X} [∀ j z, IsFiniteMeasure (K j z)]

theorem extract [Nonempty X]
    (R : Frame X) (p : C(X,Y)) (x U V : Test Y) (β : Measure Y) [IsFiniteMeasure β]
    (r1 : R.u = U.comp p) (r2 : R.v = V.comp p)
    (trans : ∀ i j, x (p i) ≠ x (p j) → R.det (i,j) ≠ 0)
    (dif : ∀ t : ℝ, β {i | x i = t} = 0)
    (hw : 0 ≤ W) (hh : 0 ≤ H) (op : IsOpen Ω) (inside : rect W H ⊆ Ω)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (nq : (interior Q)ᶜ.Nonempty)
    (hk : ∀ j, Measurable (K j))
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (bb : β.real univ ≤ B)
    (marg : ∀ b : Test Y, Tendsto (fun j => ∫ z in Q, ‖obs (K j) (b.comp p) z - ∫ y, b y ∂β‖)
      atTop (𝓝 0))
    (rep : ∀ f g, ∃ C : ℝ, 0 ≤ C ∧ price R B C f ∧ price R B C g ∧
       Nonempty (Presented Ω Q R K C f) ∧ Nonempty (Presented Ω Q R K C g)) :
    ∃ T : Pt → Measure X, (∀ z, IsFiniteMeasure (T z)) ∧ Measurable T ∧
      (∀ z, (T z).real univ ≤ B) ∧ (∀ᵐ z ∂area Q, (T z).map p = β) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ f : Test X, Tendsto (fun j => ∫ z in Q, (obs (K (s j)) f z - obs T f z)^2)
        atTop (𝓝 0)) ∧
      (∀ᵐ z ∂area Q, ∀ f : Test X, Tendsto (fun j => obs (K (s j)) f z)
        atTop (𝓝 (obs T f z))) := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using cq.measure_lt_top (μ := volume)⟩
  have h := marg 1
  rw [show (∫ y, (1 : Test Y) y ∂β) = (β univ).toReal by
    simp [Measure.real]] at h
  obtain ⟨s,hs,T,ft,ht,bt,lim⟩ := Extract.choose_law cq
    (show ∀ᵐ z ∂area Q, z ∈ Q from full.mono fun _ hz => interior_subset hz)
    hk bk (measure_ne_top β univ) bb h
  let : ∀ z, IsFiniteMeasure (T z) := ft
  let A (j : ℕ) := K (s j)
  have tr {C f} (d : Presented Ω Q R K C f) : Nonempty (Presented Ω Q R A C f) :=
    ⟨⟨d.data ∘ s, d.loss.comp hs.tendsto_atTop, d.tips.comp hs.tendsto_atTop,
      fun j => d.x (s j),fun j => d.y (s j)⟩⟩
  have model : ∀ f g, ∃ C : ℝ, 0 ≤ C ∧ price R B C f ∧ price R B C g ∧
       Nonempty (Presented Ω Q R A C f) ∧ Nonempty (Presented Ω Q R A C g) := by
    intro f g
    obtain ⟨C,hc,a,b,⟨d⟩,⟨e⟩⟩ := rep f g
    exact ⟨C,hc,a,b,tr d,tr e⟩
  obtain ⟨label,strong,t,ht',ae⟩ := endpoint (K := A) (T := T)
    R p x U V β r1 r2 trans dif hw hh op inside cq sub full nq
    (fun j => hk (s j)) ht (fun j => bk (s j)) (Eventually.of_forall bt) lim
    (fun b => (marg b).comp hs.tendsto_atTop) model
  exact ⟨T,ft,ht,bt,label,s ∘ t,hs.comp ht',fun f => (strong f).comp ht'.tendsto_atTop,ae⟩

end Mom101

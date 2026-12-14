import MomentLabel101
import MomentRect101

/-! One-label formulation. There is no second joint limit, no independent
two-point disintegration assumption, and no assumed law of the limit label. -/

open MeasureTheory Set Filter Topology Rect101 Rect101.Shift
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  {Q Ω : Set Pt} {B C W H : ℝ}

abbrev obs (K : Pt → Measure X) (f : Test X) (z : Pt) := ∫ a, f a ∂K z

/-- The original currents on a compact set Q (not mollified). -/
structure Presented (Ω Q : Set Pt) (R : Frame X)
    (K : ℕ → Pt → Measure X) (C : ℝ) (f : Test X) where
  data : ℕ → Leaf Ω C
  loss : Tendsto (fun j => (data j).loss) atTop (𝓝 0)
  tips : Tendsto (fun j => (data j).tips) atTop (𝓝 0)
  x : ∀ j, (data j).X =ᵐ[area Q] obs (K j) (R.u * f)
  y : ∀ j, (data j).Y =ᵐ[area Q] obs (K j) (R.v * f)

variable {R : Frame X} {K : ℕ → Pt → Measure X} {T : Pt → Measure X}
  [∀ j z, IsFiniteMeasure (K j z)] [∀ z, IsFiniteMeasure (T z)]

def price (R : Frame X) (B C : ℝ) (f : Test X) :=
  B * ‖R.u*f‖ ≤ C ∧ B * ‖R.v*f‖ ≤ C

def Presented.represent [IsFiniteMeasure (area Q)] {f : Test X}
    (d : Presented Ω Q R K C f) (op : IsOpen Ω)
    (hk : ∀ j, Measurable (K j)) (ht : Measurable T)
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (bt : ∀ᵐ z ∂area Q, (T z).real univ ≤ B) (pf : price R B C f) :
    Realization Ω Q R (fun j => Law.ofKernel (K j) (hk j) (bk j))
      (Law.ofKernel T ht bt) C f :=
  Realization.ofLeaf op d.data d.loss d.tips d.x d.y
    ((pick_bdd ht bt (R.u*f)).bd.mono fun z e =>
      (show |obs T (R.u*f) z| ≤ C from (Real.norm_eq_abs _ ▸ e).trans pf.1))
    ((pick_bdd ht bt (R.v*f)).bd.mono fun z e =>
      (show |obs T (R.v*f) z| ≤ C from (Real.norm_eq_abs _ ▸ e).trans pf.2))

/-- First-moment-only endpoint. K j z is the actual local measure at point z,
T z a candidate spatial weak limit, p forgets the extra coordinate. -/
theorem endpoint
    (R : Frame X) (p : C(X,Y)) (x U V : Test Y) (β : Measure Y) [IsFiniteMeasure β]
    (r1 : R.u = U.comp p) (r2 : R.v = V.comp p)
    (trans : ∀ i j, x (p i) ≠ x (p j) → R.det (i,j) ≠ 0)
    (dif : ∀ t : ℝ, β {i | x i = t} = 0)
    (hw : 0 ≤ W) (hh : 0 ≤ H) (op : IsOpen Ω) (inside : rect W H ⊆ Ω)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (nq : (interior Q)ᶜ.Nonempty)
    (hk : ∀ j, Measurable (K j)) (ht : Measurable T)
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (bt : ∀ᵐ z ∂area Q, (T z).real univ ≤ B)
    (weak : ∀ f : Test X, ∀ r : Pt →ᵇ ℝ, Tendsto (fun j => ∫ z in Q, r z * obs (K j) f z)
      atTop (𝓝 (∫ z in Q, r z * obs T f z)))
    (marg : ∀ b : Test Y, Tendsto (fun j => ∫ z in Q, ‖obs (K j) (b.comp p) z - ∫ y, b y ∂β‖)
      atTop (𝓝 0))
    (rep : ∀ f g, ∃ C : ℝ, 0 ≤ C ∧ price R B C f ∧ price R B C g ∧
       Nonempty (Presented Ω Q R K C f) ∧ Nonempty (Presented Ω Q R K C g)) :
    (∀ᵐ z ∂area Q, (T z).map p = β) ∧
    (∀ f : Test X, Tendsto (fun j => ∫ z in Q, (obs (K j) f z - obs T f z)^2)
      atTop (𝓝 0)) ∧
    (∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂area Q, ∀ f : Test X,
       Tendsto (fun j => obs (K (s j)) f z) atTop (𝓝 (obs T f z))) := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using cq.measure_lt_top (μ := volume)⟩
  let F (j : ℕ) : Law (area Q) X := Law.ofKernel (K j) (hk j) (bk j)
  let L : Law (area Q) X := Law.ofKernel T ht bt
  have a : Rectangle Ω Q R F L W H := by
    refine ⟨⟨?_,weak⟩,hw,hh,op,inside,cq,sub,full,nq,?_⟩
    · exact fun f => ⟨B * ‖f‖, fun j => pick_bdd (hk j) (bk j) f, pick_bdd ht bt f⟩
    · intro f g
      obtain ⟨C,hc,pf,pg,⟨d⟩,⟨e⟩⟩ := rep f g
      exact ⟨C,hc,⟨d.represent op hk ht bk bt pf⟩,⟨e.represent op hk ht bk bt pg⟩⟩
  have q := Law.identify_label p β a.bounds a.weak marg
  have ha := q.mono fun z hz => R.off_diag (L.atZ z) (x.comp p)
    (frame_of_labels p x β dif hz) trans
  let A (f : Test X) := ∃ b : Test Y, f = b.comp p
  have one : A 1 := ⟨1,rfl⟩
  have u (f) (hf : A f) : A (R.u*f) := by
    obtain ⟨b,rfl⟩ := hf
    exact ⟨U*b, by rw [r1]; rfl⟩
  have v (f) (hf : A f) : A (R.v*f) := by
    obtain ⟨b,rfl⟩ := hf
    exact ⟨V*b, by rw [r2]; rfl⟩
  have same' (b : Test Y) : ∀ᵐ z ∂area Q, L.pick (b.comp p) z = ∫ y, b y ∂β := by
    filter_upwards [q] with z hz
    rw [← hz,integral_map p.continuous.measurable.aemeasurable b.continuous.aestronglyMeasurable]
    rfl
  have marg' (f : Test X) (h : A f) :
      Tendsto (fun j => ∫ z in Q, ‖(F j).pick f z - L.pick f z‖) atTop (𝓝 0) := by
    obtain ⟨b,rfl⟩ := h
    refine (marg b).congr fun j => integral_congr_ae ?_
    filter_upwards [same' b] with z hz
    rw [hz]
    rfl
  have out := a.strong ha one u v marg'
  exact ⟨q,out,Law.ae_weak a.bounds out⟩

end Mom101


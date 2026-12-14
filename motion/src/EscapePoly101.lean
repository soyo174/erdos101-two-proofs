import EscapeClosed101
import Mathlib.Analysis.Calculus.ContDiff.Convolution
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
  {a : Y → Pt} {R : Pt × Y → ℝ} {d : ℝ} [MeasurableSpace E] [BorelSpace E] {u : Y → ℝ}


def KernelRule (Q : Set Pt) (β : Measure Y) (a : Y → Pt) (F : C(Y,E →L[ℝ] ℝ))
    (u : Y → ℝ) (P : Submodule ℝ (Pt → E)) : Prop :=
  ∀ {U : Set Pt}, Convex ℝ U → IsOpen U → U ⊆ interior Q →
    ∀ f : Pt → E, ContDiff ℝ (2:ℕ) f → PDE U β a F u 0 f → ∃ p ∈ P, EqOn f p U

theorem Affine.family (p : Affine Q β a F g R 0) (mg : Measurable g)
    (sp : Spans β F) (x : Y → ℝ) (dif : ∀ t : ℝ, β {y | x y = t} = 0)
    (cr : ∀ i j, x i ≠ x j → Cross (a i) (a j))
    (cp : IsCompact Q) (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    (off : Offset R a u) (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (cv : Convex ℝ Q)
    (P : Submodule ℝ (Pt → E)) [FiniteDimensional ℝ P]
    (kernel : KernelRule Q β a F u P) :
    ∃ q ∈ P, ∀ᵐ z ∂area Q, g z = q z := by
  have localEq (n : ℕ) : ∃ q ∈ P, ∀ᵐ z ∂area (interior (shell Q n)), g z = q z := by
    obtain ⟨f,hf,cg,eq⟩ := p.smooth mg sp x dif cr cp bounded off
      (shell_compact cp n) (shell_inside Q n)
    refine closed_family P f (ae_restrict_of_ae_restrict_of_subset interior_subset cg)
      ?_ isOpen_interior.measurableSet
    filter_upwards [eq] with j q
    apply kernel (shell_convex cv n).interior isOpen_interior
      (interior_subset.trans (shell_inside Q n)) (f j) (hf j)
    exact q.mono fun _ h z hz => h z (interior_subset hz)
  choose f mem eq using localEq
  refine closed_family P f ?_ (Eventually.of_forall fun n =>
    ⟨f n,mem n,Set.eqOn_refl _ _⟩) cp.measurableSet
  have a : ∀ᵐ z ∂volume, ∀ n, z ∈ interior (shell Q n) → g z = f n z :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' isOpen_interior.measurableSet).mp (eq n)
  filter_upwards [full,ae_restrict_of_ae a] with z hz ha
  exact tendsto_const_nhds.congr' ((shell_event hz).mono fun n hn => ha n hn)

theorem Affine.poly (p : Affine Q β a F g R 0) (mg : Measurable g)
    (sp : Spans β F) (x : Y → ℝ) (dif : ∀ t : ℝ, β {y | x y = t} = 0)
    (cr : ∀ i j, x i ≠ x j → Cross (a i) (a j))
    (cp : IsCompact Q) (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    (off : Offset R a u) (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (cv : Convex ℝ Q)
    (P : Submodule ℝ (Pt → E)) [FiniteDimensional ℝ P]
    (kernel : KernelRule Q β a F u P)
    {M : Pt → Pt} {S : Set C(Pt,E)}
    (matchS : ∀ p ∈ P, ∃ q ∈ S, ∀ z, p z = q (M z)) :
    ∃ q ∈ S, ∀ᵐ z ∂area Q, g z = q (M z) := by
  obtain ⟨q,hq,cq⟩ := p.family mg sp x dif cr cp bounded off full cv P kernel
  obtain ⟨u,hu,cu⟩ := matchS q hq
  exact ⟨u,hu,cq.mono (fun z e => e.trans (cu z))⟩

end Mom101.Escape

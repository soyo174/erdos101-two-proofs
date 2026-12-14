import EscapeFlagExit101
import ApertureNimbusMargins101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet

namespace Pack
variable {Y : Type} [MeasurableSpace Y] {ρ : Kernel Pt (Fin 4 → Y)} [IsFiniteKernel ρ]
    {γ : Measure (Fin 4 → Y)} {z : Pt}

def four {A : Type} [Add A] (q : Fin 4 → A) : A := (q 0 + q 1) + (q 2 + q 3)

def pool (ρ : Kernel Pt (Fin 4 → Y)) : Kernel Pt Y :=
  four (fun i => ρ.map (fun w => w i))

def next (i : Fin 4) : Fin 4 := i + 1
lemma distinct (i : Fin 4) : i ≠ next i := by decide +revert

def edge (i : Fin 4) (w : Fin 4 → Y) := (w i,w (next i))

lemma me (i : Fin 4) : Measurable (edge (Y := Y) i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

def edges (γ : Measure (Fin 4 → Y)) : Measure (Y × Y) :=
  four (fun i => γ.map (edge i))

instance pool_finite : IsFiniteKernel (pool ρ) := by unfold pool four; infer_instance

omit [IsFiniteKernel ρ] in
lemma gate {s : Set Y} (m : MeasurableSet s) :
    pool ρ z s ≠ 0 ↔ ∃ i, ρ z {w | w i ∈ s} ≠ 0 := by
  simp only [pool,four,add_apply,Kernel.map_apply _ (measurable_pi_apply _),
    Measure.add_apply,Measure.map_apply (measurable_pi_apply (X := fun _ : Fin 4 => Y) _) m]
  simp only [ne_eq,add_eq_zero,Fin.exists_fin_succ,Fin.exists_fin_zero,Set.preimage]
  simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  tauto

lemma dominated (ρ : Kernel Pt (Fin 4 → Y)) (z : Pt) (i : Fin 4) :
    (ρ z).map (fun w => w i) ≪ pool ρ z := by
  refine Measure.AbsolutelyContinuous.mk fun s ms null => ?_
  rw [Measure.map_apply (measurable_pi_apply _) ms]
  by_contra nz
  exact ((gate ms).mpr ⟨i,nz⟩) null

lemma strong (ρ : Kernel Pt (Fin 4 → Y)) [IsFiniteKernel ρ] (z : Pt)
    (h : ∃ σ : Measure Y, IsFiniteMeasure σ ∧
         (ρ z).map (fun w => (w 0,w 1)) ≪ σ.prod σ) :
    (ρ z).map (fun w => (w 0,w 1)) ≪ (pool ρ z).prod (pool ρ z) := by
  obtain ⟨σ,_,hs⟩ := h
  exact Aperture101.Motion.Nimbus.quartet_ac hs (dominated _ _ _) (dominated _ _ _)

lemma raw {u : Y × Y → Pt} (mu : Measurable u) {r : (Fin 4 → Y) → Pt}
    (mr : Measurable r)
    (h : volume ⊗ₘ ρ = γ.map (fun w => (r w,w)))
    (com : ∀ᵐ w ∂γ, ∀ i, u (edge i w) = r w) :
    volume ⊗ₘ pool ρ = (edges γ).map (fun i => (u i,i.1)) := by
  have step (i : Fin 4) : volume ⊗ₘ (ρ.map (fun w => w i)) =
      (γ.map (edge i)).map (fun j => (u j,j.1)) := by
    let p := fun w : Pt × (Fin 4 → Y) => (w.1,w.2 i)
    have mp : Measurable p := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have eq : volume ⊗ₘ (ρ.map (fun w => w i)) = (volume ⊗ₘ ρ).map p := by
      ext s ms
      rw [Measure.compProd_apply ms,Measure.map_apply mp ms,Measure.compProd_apply (ms.preimage mp)]
      refine lintegral_congr fun z => ?_
      rw [Kernel.map_apply _ (measurable_pi_apply _),
        Measure.map_apply (measurable_pi_apply _) (ms.preimage measurable_prodMk_left)]
      rfl
    rw [eq,h,Measure.map_map mp (mr.prodMk measurable_id'),
      Measure.map_map (mu.prodMk measurable_fst) (me i)]
    exact Measure.map_congr (by filter_upwards [com] with w hw; exact Prod.ext (hw i).symm rfl)
  simp only [pool,edges,four,Measure.compProd_add_right,Measure.map_add _ _
    (mu.prodMk measurable_fst),step]

end Pack
end Mom101.Escape.Jet

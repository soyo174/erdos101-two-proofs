import PaletteStrength101
import ApertureNimbusFest101
import EscapeSpokes101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
open ProbabilityTheory Mom101.Escape.Jet Rect101
open Burst.Meter (Band Gauge Concentrates facade leadIn spoke combined Oblique Checkpoint
  anchored Dispersion Remote)
open Ridge.Compression (Mode)
open Array101.Wave (Strong)
noncomputable section
set_option maxHeartbeats 1000000
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {x y : C(L,ℝ)} {d m : ℕ}
  [CompactSpace L] {U V' : C(L,ℝ)} {Z : Fin m → C(L,ℝ)}
  {B : ℕ → V → Fin m → ℝ} {wave : ℕ → Mode V ℝ}


abbrev Notes (m : ℕ) := (Fin (m+2) → ℝ) × ℝ
def shells (m : ℕ) (δ:ℝ) (on : Prop) : Set (Notes m) :=
  {q | δ ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧ (on ∨ q.2=0)}

variable {σ : Prop} {δ : ℝ}

theorem shells_compact (m:ℕ) (δ:ℝ) (on:Prop) : IsCompact (shells m δ on) := by
  have cl:IsClosed {q:Notes m | on ∨ q.2=0}:=by
    by_cases h:on
    · simp [h]
    simpa only [h,false_or] using (isClosed_eq (continuous_snd :
      Continuous (fun q:Notes m=>q.2)) (continuous_const (y:=(0:ℝ))))
  have closed:IsClosed (shells m δ on):=
    (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter cl)
  apply (isCompact_closedBall (0:Notes m) 2).of_isClosed_subset closed
  intro q h
  simpa only [Metric.mem_closedBall,dist_zero_right] using h.2.1

abbrev Caps (m : ℕ) (δ:ℝ) (on : Prop) := ↥(shells m δ on)
instance (m:ℕ) (δ:ℝ) (on:Prop) : CompactSpace (Caps m δ on) :=
  isCompact_iff_compactSpace.mp (shells_compact m δ on)

theorem Caps.live (q : Caps m δ σ) (hδ:0<δ) : q.val.1≠0 ∨ q.val.2≠0 := by
  by_contra! no
  have e:q.val=0:=Prod.ext no.1 no.2
  have p:=q.property.1
  rw [e,norm_zero] at p
  exact hδ.not_ge p

def flare (x U V' : C(L,ℝ)) (Z:Fin m → C(L,ℝ)) (q:Caps m δ σ) (z:(ℝ×ℝ)×L) : ℝ :=
  ray x Z z.2 q.val.1 + (V' z.2 - z.1.1 * U z.2) * q.val.2

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
theorem flare_cont (x U V' : C(L,ℝ)) (Z:Fin m → C(L,ℝ)) :
    Continuous (Function.uncurry (flare (σ:=σ) (δ:=δ) x U V' Z)) := by
  change Continuous (fun a : Caps m δ σ × ((ℝ×ℝ)×L) => flare x U V' Z a.1 a.2)
  simp only [flare,ray_val]
  fun_prop

theorem shells_admit {a b c:ℝ} {v:Fin m→ℝ} (h₁:Box 2 a) (h₂:Box 2 b)
    (h₃:Box 1 c) (h₄:∀j,Box 1 (v j)) (live:δ≤Net.rad c ∨ ∃j,δ≤Net.rad (v j))
    (tag:σ ∨ c=0) : (leadIn a (leadIn b v),c) ∈ shells m δ σ := by
  let a0:=leadIn a (leadIn b v)
  have rad (z:ℝ) : Net.rad z=|z| := by
    unfold Net.rad
    split
    · exact (abs_of_nonpos ‹_›).symm
    · exact (abs_of_pos (lt_of_not_ge ‹_›)).symm
  have v₁ : ∀j, |v j| ≤ 2 := fun j=> (abs_le.mpr (h₄ j)).trans (by norm_num)
  have top:‖a0‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).2
    simp only [Fin.forall_fin_succ,a0,leadIn, Fin.cases_zero,Fin.cases_succ,Real.norm_eq_abs]
    exact ⟨abs_le.mpr h₁,abs_le.mpr h₂,v₁⟩
  refine ⟨?_,?_,tag⟩
  · rw [Prod.norm_def,Real.norm_eq_abs]
    rcases live with q|⟨j,q⟩
    · rw [rad] at q; exact le_max_of_le_right q
    rw [rad] at q
    apply le_max_of_le_left
    refine q.trans ?_
    simpa only [a0,leadIn,Fin.cases_succ,Real.norm_eq_abs] using norm_le_pi_norm a0 j.succ.succ
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact max_le top ((abs_le.mpr h₃).trans (by norm_num))

theorem Caps.inhabited (h:δ≤1) (σ:Prop) : Nonempty (Caps m δ σ) := by
  let v:Fin (m+2)→ℝ:=fun _=>1
  have t:‖v‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro j; simp [v])
  have b:(1:ℝ)≤‖v‖:=by simpa only [v,norm_one] using norm_le_pi_norm v 0
  refine ⟨⟨(v,0),?_,?_,Or.inr rfl⟩⟩
  · rw [Prod.norm_def]; exact le_max_of_le_left (h.trans b)
  rw [Prod.norm_def,norm_zero]
  exact max_le (t.trans (by norm_num)) (by norm_num)

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
theorem flare_value {a b c:ℝ} {v:Fin m→ℝ}
    (tag:(leadIn a (leadIn b v),c)∈shells m δ σ) (u:L) (w:ℝ×ℝ) :
    flare x U V' Z ⟨_,tag⟩ (w,u) =
    a+b*x u + ((V' u-w.1*U u)*c+Harp.dot (fun j=>Z j u) v) := by
  simp only [flare,ray_dot,Burst.Meter.spoke,Burst.Meter.leadIn_dot]
  ring
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.Caps.live
#print axioms Aperture101.Motion.Nimbus.flare_cont
#print axioms Aperture101.Motion.Nimbus.shells_admit
#print axioms Aperture101.Motion.Nimbus.flare_value
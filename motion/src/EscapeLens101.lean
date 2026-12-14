import EscapeRole101
import PaletteSpokes101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i : Fin 4} {x y : C(L,ℝ)} {d : ℕ}

open ProbabilityTheory Mom101.Escape.Jet Rect101
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace L]
    {l : C(L,E →L[ℝ] ℝ)} {P : Rect101.Shift.Pt →L[ℝ] E}


open Burst.Meter (residue Contact Remote)
open Ridge.Compression (Mode)
open Meridian (name)

open Burst.Meter (leadIn spoke faint_feature)
variable {m : ℕ}

def ray (x : C(L,ℝ)) (Z : Fin m → C(L,ℝ)) :
    C(L,(Fin (m+2) → ℝ) →L[ℝ] ℝ) where
  toFun u := ContinuousLinearMap.proj 0 + x u • ContinuousLinearMap.proj 1 +
    ∑ j, Z j u • ContinuousLinearMap.proj j.succ.succ
  continuous_toFun := by fun_prop

def pencil (m : ℕ) : Shift.Pt →L[ℝ] (Fin (m+2) → ℝ) :=
  ContinuousLinearMap.pi (fun i => Fin.cases (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ => 0)) i)

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
theorem ray_val (x : C(L,ℝ)) (Z : Fin m → C(L,ℝ)) (u : L) (a : Fin (m+2) → ℝ) :
    ray x Z u a = a 0 + x u * a 1 + ∑ j, Z j u * a j.succ.succ := by
  simp [ray]

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
theorem ray_chart (x : C(L,ℝ)) (Z : Fin m → C(L,ℝ)) :
    Mom101.Escape.Jet.Chart x (ray x Z) (pencil m) := by
  intro u v
  rw [ray_val]
  have e (j : Fin m) : pencil m v j.succ.succ = 0 := rfl
  simp [e,lvl,show pencil m v 1 = v.1 by rfl,show pencil m v 0 = v.2 by rfl]
  ring

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
theorem ray_dot (x : C(L,ℝ)) (Z : Fin m → C(L,ℝ)) (u : L) (a : Fin (m+2) → ℝ) :
    ray x Z u a = Harp.dot (Burst.Meter.spoke (fun i => x i) (fun i j => Z j i) u) a := by
  rw [ray_val]
  simp only [Harp.dot,Burst.Meter.spoke,leadIn,Variation.tot,List.finRange_succ,List.map_cons,
    List.map_map,Function.comp_def,Fin.cases_zero,Fin.cases_succ,one_mul,List.sum_cons]
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp [add_assoc]


omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] [CompactSpace L] in
lemma Panel.ray_soft (p : Panel A ss tt f X Y W x y R d D)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    (a : Fin (m+2) → ℝ) :
    Foyer.Faint A ss tt X (fun n i => ray x Z (f n i) a) := by
  refine Burst.Meter.faint_feature p.gauge columns a ?_
  apply A.more (A.both p.labels be)
  rintro n ⟨hx,hz⟩ i hi
  rw [ray_dot]
  have eq : (fun j => Z j (f n i)) = B n i := funext (hz _ hi)
  dsimp only [Burst.Meter.spoke]
  rw [(hx _ hi).1,eq]

end
end Aperture101.Motion.Nimbus

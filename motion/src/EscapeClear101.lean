import EscapeSpokes101
import EscapeFourNull101
import RectCharts101
import ApertureFoyerHead101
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

open Burst.Meter (facade trio Checkpoint leadIn_eta facade_dot leadIn_dot)

omit [CompactSpace L] in
theorem Panel.ray_clear (p : Panel A ss tt f X Y W x y R d D) (s : Season A ss tt f)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    (clean : Clean A ss (fun n => facade (X n) (Y n) (B n)))
    (a : Fin (m+2) → ℝ) (na : a ≠ 0) (c : ℝ) :
    (s.ν : Measure L) {v | ray x Z v a = c * y v} = 0 := by
  obtain ⟨u,b,rfl⟩ := leadIn_eta a
  obtain ⟨v,g,rfl⟩ := leadIn_eta b
  let a := leadIn u (leadIn v g)
  rw [show {v | ray x Z v a = c * y v} = {w | ray x Z w a - c * y w = 0} by
    ext; exact sub_eq_zero.symm]
  refine s.linear_null clean (faint_facade p.gauge columns) p.rp p.dp p.large p.regular
    (trio u v (-c) g) ?_ (by fun_prop) ?_
  · by_contra! all
    apply na
    ext j
    cases j using Fin.cases with
    | zero => exact all 0
    | succ j =>
      cases j using Fin.cases with
      | zero => exact all 1
      | succ j => exact all j.succ.succ.succ
  · apply A.more (A.both p.labels be)
    rintro n ⟨attrs,extra⟩ i hi
    have eq : (fun j => Z j (f n i)) = B n i := funext (extra _ hi)
    rw [ray_dot,facade_dot]
    dsimp only [Burst.Meter.spoke]
    rw [eq,attrs i hi |>.1,attrs i hi |>.2,leadIn_dot,leadIn_dot]
    ring

theorem suitable {C : Cloud L} {γ : Measure (Fin 4 → L)} [IsFiniteMeasure γ]
    (line : ∀ᵐ w ∂γ, Pack.orient C w)
    (K : ℝ) (hk : C.K ≤ K)
    (hp : ∀ i j : Fin 4, i ≠ j →
      let η := γ.map (two i j)
      η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
      η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume) :
    ∀ᵐ z ∂γ.map (Pack.pos C), Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank z) := by
  have cp := zero_lt_one.trans_le (C.big.trans hk)
  refine C.charts γ cp cp.le (fun i j ne => (hp i j ne).1)
    (line.mono fun _ hw i j ne => (hw.slope i j ne).2) ?_
  have k := (hp 0 1 (by decide)).2
  rw [Measure.map_map (C.mf.comp C.mp) (show Measurable (two (L := L) 0 1)
    from (measurable_pi_apply _).prodMk (measurable_pi_apply _))] at k
  exact k

end
end Aperture101.Motion.Nimbus

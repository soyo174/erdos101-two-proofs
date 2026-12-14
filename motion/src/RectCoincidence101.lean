import ApertureNimbusRoll101
import ApertureNimbusRent101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)
open ProbabilityTheory
open Burst.Meter (Cards)
open Rect101.Shift.Cut.Sight (Chart)
variable [CompactSpace L] {Q : Type} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [Nonempty Q] {G : Q → Plane × L → ℝ}

omit [MetricSpace L] [BorelSpace L] [CompactSpace L] [SecondCountableTopology L]
  [MetricSpace Q] [CompactSpace Q] [BorelSpace Q] [Nonempty Q] in
private theorem cloud_away (g : V → L) (h : List (Quad V) → Q)
    {S : Set (Twin L Q)} (ms : MeasurableSet S) (cs : List (List (Quad V)))
    (b : ∀ c ∈ cs, ∀ e ∈ c, ∀ e' ∈ c, twin g h c (e,e') ∉ S) :
    cloud g h cs S = 0 := by
  classical
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [cloud_cons,Measure.add_apply,ih (fun d hd => b d (List.mem_cons_of_mem _ hd)), add_zero,
      dust_apply g h c ms]
    have no : count (c ×ˢ c) (fun u => twin g h c u ∈ S) = 0 := by
      simp only [count,List.length_eq_zero_iff,List.filter_eq_nil_iff]
      rintro ⟨i,j⟩ ij
      exact fun u => b c (by simp) i (List.mem_product.mp ij).1 j (List.mem_product.mp ij).2 (of_decide_eq_true u)
    rw [no,Nat.cast_zero,ENNReal.zero_div]

omit [CompactSpace L] in
private theorem Roll.consume (r : Roll A ss tt f X W G)
    (μ : ProbabilityMeasure (Twin L Q))
    (conv : Tendsto (fun n => batch (f n) (r.qs n) (r.cs n)) (asFilter A) (𝓝 μ))
    (F : Twin L Q → ℝ) (cf : Continuous F)
    (cost : ∀ᶠ n in asFilter A, 0 < (r.cs n).flatten.length ∧
      ∀ c ∈ r.cs n, ∀ e ∈ c, ∀ e' ∈ c, F (twin (f n) (r.qs n) c (e,e')) ≤ r.ε n) :
    ∀ᵐ t ∂(μ : Measure (Twin L Q)), F t ≤ 0 := by
  have single (j : ℕ) : ∀ᵐ t ∂(μ : Measure (Twin L Q)), F t ≤ 1/(j+1:ℝ) := by
    let U := {t | 1/(j+1:ℝ) < F t}
    have uo : IsOpen U := isOpen_lt continuous_const cf
    rw [ae_iff]
    simp only [not_le]
    apply le_antisymm _ bot_le
    apply weak_open conv uo
    filter_upwards [cost,r.small.eventually (Iio_mem_nhds (by positivity : 0<1/(j+1:ℝ)))]
      with n hn ne
    have nil : cloud (f n) (r.qs n) (r.cs n) U = 0 :=
      cloud_away _ _ uo.measurableSet _ (fun c hc i hi j hj e =>
        (lt_of_le_of_lt (hn.2 c hc i hi j hj) ne).not_gt e)
    rw [batch_apply hn.1,nil,mul_zero]; exact le_rfl
  filter_upwards [ae_all_iff.mpr single] with t ht
  exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall ht)

omit [CompactSpace L] in
theorem Roll.coincidence (r : Roll A ss tt f X W G) (p : Panel A ss tt f X Y W x y R d D)
    (μ : ProbabilityMeasure (Twin L Q))
    (conv : Tendsto (fun n => batch (f n) (r.qs n) (r.cs n)) (asFilter A) (𝓝 μ))
    (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (cg : Continuous (Function.uncurry G))
    (clean : ∀ᵐ v ∂(μ : Measure (Twin L Q)).map pair, C.x v.1 ≠ C.x v.2) :
    ∀ᵐ t ∂(μ : Measure (Twin L Q)),
      C.point (pair t) = C.point (front t 0,front t 1) ∧
      G (home t).2 (C.point (front t 0,front t 1),tag t) = 0 ∧
      location x y (home t).1 = C.point (front t 0,front t 1) := by
  let P (t : Twin L Q) := location x y (front t)
  let F (t : Twin L Q) :=
    max (1-(x (front t 1)-x (front t 0))) (max |G (home t).2 (P t,tag t)|
      (max (dist (location x y (back t)) (P t)) (dist (location x y (home t).1) (P t))))
  have cp : Continuous P := (location_continuous x y).comp front_cont
  have cf : Continuous F := by
    have gc : Continuous (fun t : Twin L Q => G (home t).2 (P t,tag t)) :=
      cg.comp ((continuous_snd.comp home_cont).prodMk (cp.prodMk tag_cont))
    have b := (location_continuous x y).comp (back_cont (Q:=Q))
    have u := (location_continuous x y).comp (continuous_fst.comp (home_cont (Q:=Q)))
    exact Continuous.max (by fun_prop) (gc.abs.max ((b.dist cp).max (u.dist cp)))
  have lim : ∀ᵐ t ∂(μ : Measure (Twin L Q)), F t ≤ 0 := by
    apply r.consume μ conv F cf
    filter_upwards [(eventual_iff _).mpr r.free,(eventual_iff _).mpr p.placed,
      (eventual_iff _).mpr (p.large 1)] with n hn hp sp
    refine ⟨paid_nonempty sp hn.1,?_⟩
    intro c hc i hi j hj
    have placed (e : Quad V) (he : e ∈ c) :=
      hp e (hn.1.sub (List.mem_flatten.mpr ⟨c,hc,he⟩))
    have close (e : Quad V) (he : e ∈ c) : dist (W n e) (W n i) ≤ r.ε n := by
      obtain ⟨g,h⟩ := hn.1.close c hc i hi e he
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      exact max_le (abs_le.mpr g) (abs_le.mpr h)
    have hpos : 0 < c.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hi)
    obtain ⟨k,hk,eq⟩ := root_row (f n) (r.qs n) hpos
    change max (1-(x (quartet (f n) i 1)-x (quartet (f n) i 0)))
      (max |G (r.qs n c) (location x y (quartet (f n) i),f n i.a)|
        (max (dist (location x y (quartet (f n) j)) (location x y (quartet (f n) i)))
          (dist (location x y (root (f n) (r.qs n) c).1) (location x y (quartet (f n) i))))) ≤ _
    rw [eq,(placed i hi).2.2,(placed j hj).2.2,(placed k hk).2.2]
    exact max_le (le_trans (by linarith [(placed i hi).1 0 1 (by decide)] :
      1-(x (quartet (f n) i 1)-x (quartet (f n) i 0)) ≤ 0)
        ((dist_nonneg (x:=W n j) (y:=W n i)).trans (close j hj)))
      (max_le (hn.2 c hc i hi) (max_le (close j hj) (close k hk)))
  filter_upwards [lim,ae_of_ae_map pair_meas.aemeasurable clean] with t h ne
  unfold F at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (show _ ∧ _ ∧ _ ∧ _ by simpa only [max_le_iff] using h)
  have pl : C.point (front t 0,front t 1) = P t := by
    unfold P location tilt
    rw [Rect101.Shift.Cut.Sight.Cloud.point,Rect101.Shift.Cut.Sight.Cloud.cross,cx,cy,
      max_eq_right (by linarith : 1 ≤ x (front t 1)-x (front t 0))]
    rfl
  have pb : location x y (back t) = P t := dist_le_zero.mp h₃
  rw [pl]
  refine ⟨?_,abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _)),dist_le_zero.mp h₄⟩
  have known (w : Row L) (eq : location x y w = P t) :
      C.y (w 0) = (P t).1*C.x (w 0)+(P t).2 := by
    rw [cx,cy,←eq]
    simp [location]
  have fa := known (front t) rfl
  have ba := known (back t) pb
  change C.x (front t 0) ≠ C.x (back t 0) at ne
  have e : C.cross (pair t) = (P t).1 := by
    change (C.y (back t 0)-C.y (front t 0))/(C.x (back t 0)-C.x (front t 0)) = _
    rw [div_eq_iff (sub_ne_zero.mpr ne.symm),fa,ba]
    ring
  rw [Rect101.Shift.Cut.Sight.Cloud.point,e]
  exact Prod.ext rfl (by change C.y (front t 0) - (P t).1*C.x (front t 0) = _; linarith)

#print axioms Roll.coincidence

end
end Aperture101.Motion.Nimbus

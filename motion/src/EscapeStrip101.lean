import EscapeSplit101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

def Core (Q : Set Pt) (σ : Bump) :=
  interior {z | closedBall z σ.rOut ⊆ Q}

theorem candCore {R Q : Set Pt} (cp : IsCompact R) (h : R ⊆ interior Q) :
    ∀ᶠ n in atTop, R ⊆ Core Q (candle n) := by
  obtain ⟨δ,hd,u⟩ := cp.exists_cthickening_subset_open isOpen_interior h
  filter_upwards [candFit (cp.cthickening (r := δ)) isOpen_interior u] with n hn
  apply (self_subset_thickening hd R).trans
  apply interior_maximal _ isOpen_thickening
  intro z hz
  exact (closedBall_subset_cthickening (thickening_subset_cthickening δ R hz) _).trans
    (hn.trans interior_subset)

def grad (σ : Bump) (v z t : Pt) := Cargo.partialD (kernel σ) v (z-t)
def flux (σ : Bump) (v z : Pt) (g : Fn) := ∫ t, grad σ v z t * g t

def Silent (Q : Set Pt) (v : Pt) (g : Fn) : Prop :=
  ∀ n z, z ∈ Core Q (candle n) → flux (candle n) v z g = 0

theorem line {z v : Pt} (t : ℝ) :
    HasDerivAt (fun t : ℝ => z + t • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add z)

theorem equal_smooth {Q : Set Pt} (cv : Convex ℝ Q) {v : Pt} {g : Fn}
    (hi : Integrable g) (h : Silent Q v g) {s t : Pt}
    (hs : s ∈ interior Q) (ht : t ∈ interior Q) {k : ℝ} (hk : t = s + k • v) :
    ∀ᶠ n in atTop, smoothFn (candle n) g t = smoothFn (candle n) g s := by
  let γ (u : ℝ) := s + u • (k • v)
  have inc : γ '' Icc 0 1 ⊆ interior Q := by
    simpa only [segment_eq_image',hk,add_sub_cancel_left,γ] using cv.interior.segment_subset hs ht
  have cp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image (by unfold γ; fun_prop)
  let A : Cargo := ⟨Pt,volume,id,g,measurable_id,hi⟩
  filter_upwards [candCore cp inc] with n hn
  let σ := candle n
  have df (x : ℝ) : HasDerivAt (fun t => A.smear (kernel σ) (γ t))
      (A.smear (Cargo.partialD (kernel σ) (k • v)) (γ x)) x :=
    A.derivative (kreg σ) (kcp σ) line x
  have zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ‖deriv (fun t => A.smear (kernel σ) (γ t)) x‖ ≤ 0 := by
    rw [(df x).deriv]
    change ‖flux σ (k • v) (γ x) g‖ ≤ 0
    have sc : flux σ (k • v) (γ x) g = k * flux σ v (γ x) g := by
      simp only [flux,grad,Cargo.partialD,map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
    rw [sc,h n (γ x) (hn ⟨x,hx,rfl⟩),mul_zero,norm_zero]
  have le := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => (df x).differentiableAt)
    zero (convex_Icc _ _) (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
  rw [zero_mul] at le
  replace le := sub_eq_zero.mp (norm_eq_zero.mp (le.antisymm (norm_nonneg _)))
  simpa only [γ,one_smul,zero_smul,add_zero,hk,smoothFn,σ,checkAt,Cargo.smear,Cargo.test,A,id_eq] using le


def Limit (g : Fn) (z : Pt) := Tendsto (fun n => smoothFn (candle n) g z) atTop (𝓝 (g z))

theorem Silent.matches {Q : Set Pt} (cv : Convex ℝ Q) {v : Pt} {g : Fn}
    (h : Silent Q v g) (hi : Integrable g) {s t : Pt}
    (hs : s ∈ interior Q) (ht : t ∈ interior Q) {k : ℝ} (hk : t = s + k • v)
    (ls : Limit g s) (lt : Limit g t) : g t = g s :=
  tendsto_nhds_unique (lt.congr' (equal_smooth cv hi h hs ht hk)) ls

theorem simultaneously {Y : Type*} [MeasurableSpace Y] {β : Measure Y} {Q : Set Pt}
    {v : Y → Pt} {g : Y → Fn} (hi : ∀ a, Integrable (g a))
    (h : ∀ n z, z ∈ Core Q (candle n) → ∀ᵐ a ∂β, flux (candle n) (v a) z (g a) = 0) :
    ∀ᵐ a ∂β, Silent Q (v a) (g a) := by
  obtain ⟨w,hw⟩ := TopologicalSpace.exists_dense_seq Pt
  have d (n j : ℕ) : ∀ᵐ a ∂β, w j ∈ Core Q (candle n) →
      flux (candle n) (v a) (w j) (g a) = 0 := by
    by_cases hj : w j ∈ Core Q (candle n)
    · exact (h n (w j) hj).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => False.elim (hj hh)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (d n))] with a ha n z hz
  by_contra bad
  let A : Cargo := ⟨Pt,volume,id,g a,measurable_id,hi a⟩
  have cf : Continuous (fun t => flux (candle n) (v a) t (g a)) :=
    A.smooth' (kreg (candle n)) (kcp (candle n)) (v a)
  obtain ⟨j,hj⟩ := hw.exists_mem_open (isOpen_interior.inter
    (isOpen_ne_fun cf continuous_const)) ⟨z,hz,bad⟩
  exact hj.2 (ha n j hj.1)

end Mom101.Escape

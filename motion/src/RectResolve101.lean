import RectTransport101
import EscapePoly101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}

namespace Pool
open Mom101.Escape

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} (E : Equation L W)

theorem chart_cross (M : Pt ≃L[ℝ] Pt) {x y : ℝ} (ne : x ≠ y) :
    Cross (M.symm (axis x)) (M.symm (axis y)) := by
  intro h
  apply ne
  apply slope_inj M
  simp only [ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (‖M.symm (axis x)‖⁻¹) (M.symm (axis x)).2,
    sub_eq_zero.mp h]

theorem rigid :
    ∀ᵐ z ∂L.μ.map L.Γ, ∀ C : Chart Φ z, ∀ {o : Pt} {Ω Q : Set Pt} {w h : ℝ},
      0 ≤ w → 0 ≤ h → IsOpen Ω → rect w h ⊆ Ω → Ω ⊆ Metric.closedBall o 1 →
      Convex ℝ Q → IsCompact Q → Q ⊆ interior (rect w h) →
      (∀ᵐ x ∂Mom101.area Q, x ∈ interior Q) → (interior Q)ᶜ.Nonempty →
      (interior Q).Nonempty →
      (∀ t : ℝ, L.physical.base z {i | L.x i = t} = 0) →
      Spans (L.physical.base z) E.F →
      ∀ (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S],
      Stable (S : Set C(Pt,W)) →
      (∀ P ∈ S, ∀ a t,
        E.F a (P (move (L.x a) (L.y a) t)) = E.F a (P (move (L.x a) (L.y a) 0))) →
      ∀ (P : Submodule ℝ (Pt → W)) [FiniteDimensional ℝ P],
        KernelRule Q (L.physical.base z) (fun a => C.M.symm (axis (L.x a))) E.F E.U P →
        (∀ p ∈ P, ∃ q ∈ S, ∀ x, p x = q (C.M (x-o))) →
      ∀ {l : ENNReal}, 0 < l → l < volume Q →
      ∀ {r : ℕ → ℝ}, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∀ n, 0 < C.h (r n)) → (E.U = 0 → ∀ n, 0 < radius E S z o Q l (r n)) →
      E.U ≠ 0 ∧ (∃ B : Pt →L[ℝ] W, ∀ᵐ a ∂L.physical.base z, E.F a (B (axis (L.x a))) = E.U a) := by
  classical
  have ac : L.μ.map L.Γ ≪ volume :=
    (Measure.absolutelyContinuous_of_le L.bound).trans Measure.smul_absolutelyContinuous
  filter_upwards [ac.ae_le (transport E),improvement E] with z tr imp
  intro C o Ω Q w h hw hh op ins small cv cq sub full nq ne dif sp S fS stable along P fp ker matchS
    l lp hl r hr sr hp rp
  let v := fun n => radius E S z o Q l (r n)
  let H := fun n => if E.U = 0 then v n else max (v n) (C.h (r n))
  let c := fun n => if E.U = 0 then (0:ℝ) else C.h (r n) / H n
  have ph (n) : 0 < H n := by
    unfold H
    split
    · exact rp ‹_› n
    · exact (hp n).trans_le (le_max_right _ _)
  have ch (n) : v n ≤ H n := by
    unfold H; split
    · exact le_rfl
    · exact le_max_left _ _
  have cc (n) : c n ∈ Icc (0:ℝ) 1 := by
    dsimp only [c]
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · refine ⟨(div_pos (hp n) (ph n)).le,(div_le_one (ph n)).mpr ?_⟩
      rw [show H n = max (v n) (C.h (r n)) from if_neg ‹_›]
      exact le_max_right _ _
  have get (n) := trial_exists E S z o Q l (r n) hl (lt_of_le_of_lt (ch n)
    (show H n < H n * 2 by linarith [ph n]))
  choose poly mem siz using get
  obtain ⟨d,_,k,hk,lim⟩ := isCompact_Icc.tendsto_subseq (x:=c) cc
  let T : Fit E C (r ∘ k) := {
    poly := poly ∘ k
    H := H ∘ k
    c := c ∘ k
    pos := fun n => ph _
    cap := fun n => by
      rw [Function.comp_apply,abs_of_nonneg (cc _).1]
      exact (cc _).2
    scales := fun n a => by
      simp only [Function.comp_apply,c]
      split
      · simp [‹E.U = 0›]
      · rw [mul_div_right_comm]
    along := fun _ => along _ (mem _) }
  have sz (n) : l ≤ Mom101.area Q {x | ‖T.scaled o n x‖ ≤ 2} :=
    (siz (k n)).trans (measure_mono fun x hx => (T.hit_iff (o:=o) n x 2).mp hx)
  have seq := sr.comp hk.tendsto_atTop
  obtain ⟨s,hs,g,mg,tg,aff⟩ := tr C hw hh op ins small cv cq sub full nq dif sp
      (fun n => hr (k n)) seq T lim lp sz
  have cr (i j) (hij : L.x i ≠ L.x j) := chart_cross C.M hij
  have bound : ∃ N, ∀ t ∈ Q, ∀ a, ‖E.U a * (C.M (t-o)).1‖ ≤ N := by
    obtain ⟨M,hM⟩ := cq.exists_bound_of_continuousOn (f:=fun t => (C.M (t-o)).1) (by fun_prop)
    exact ⟨‖E.U‖*M,fun x hx a => (norm_mul _ _).le.trans
      (mul_le_mul (E.U.norm_coe_le_norm a) (hM x hx) (norm_nonneg _) (norm_nonneg _))⟩
  have off : Offset (fun p => E.U p.2 * (C.M (p.1-o)).1)
      (fun i => C.M.symm (axis (L.x i))) E.U := by
    intro x a t
    simp only [add_sub_right_comm, map_add,map_sub,map_smul,ContinuousLinearEquiv.apply_symm_apply,
      Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,axis]
    ring
  have dn : d ≠ 0 := by
    intro d0
    subst d
    obtain ⟨q,hq,eq⟩ := aff.poly mg sp L.x dif cr cq bound off full cv P ker
      (M:=fun x => C.M (x-o)) (S:=(S:Set C(Pt,W))) matchS
    have tg' : ∀ᵐ x ∂volume.restrict Q, Tendsto (fun n => T.scaled o (s n) x)
        atTop (𝓝 (q (C.M (x-o)))) :=
      (tg.and eq).mono fun _ h => h.2 ▸ h.1
    have strict := imp C cq (sub.trans (interior_subset.trans (ins.trans small)))
      hl (fun n => hr (k n)) seq T _ stable (fun _ => mem _) q hq hs tg' (δ:=1/2) (by norm_num)
    obtain ⟨n,⟨q',hq',err⟩,smallc⟩ := (strict.and_eventually (lim.eventually_lt_const one_pos)).exists
    have b := comparison E S z o Q l (r (k n)) (mul_nonneg (ph (k n)).le
      (show (0:ℝ) ≤ 1/2 by norm_num)) hq' err.le
    have eqv : H (k n) = v (k n) := by
      by_cases e : E.U = 0
      · exact if_pos e
      · by_contra bad
        have u : v (k n) < H (k n) := lt_of_le_of_ne (ch _) (Ne.symm bad)
        have hi : H (k n) = C.h (r (k n)) := by
          conv_lhs => unfold H; rw [if_neg e]
          exact max_eq_right (le_of_not_gt fun a => by
            simp only [H,if_neg e,max_eq_left a.le] at u; exact u.false)
        simp only [c,Function.comp_apply,if_neg e,hi,div_self (hp _).ne',lt_self_iff_false] at smallc
    change v (k n) ≤ _ at b
    linarith [ph (k n)]
  obtain ⟨B,b⟩ := aff.linear mg sp L.x dif cr cq bound off ne dn
  refine ⟨?_,B.comp C.M.symm.toContinuousLinearMap,b⟩
  intro hu
  apply dn
  apply tendsto_nhds_unique lim
  simpa only [Function.comp_def,c,if_pos hu] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop:Filter ℕ)))

omit [BorelSpace A] [CompactSpace A] [SecondCountableTopology A] [Nonempty A] in
/-- If there is no exact fit on positive marked mass, at typical
occupied centers and any positive area threshold one can choose
shrinking scales with strictly positive optimal error. -/
theorem positive :
    ∀ᵐ z ∂L.μ.map L.Γ, ∀ C : Chart Φ z, ∀ {o : Pt} {Q : Set Pt},
      IsCompact Q → Q ⊆ Metric.closedBall o 1 →
      ∀ {l : ENNReal}, 0 < l → l < volume Q →
      ∀ (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S],
      (∀ P ∈ S, ¬ Touch E P) →
      ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < C.h (r n)) ∧ ∀ n, 0 < radius E S z o Q l (r n) := by
  obtain ⟨f,mf,_,hf⟩ := bounded_rn _ _ L.bound
  let D := {x | f x ≠ 0}
  have mD : MeasurableSet D := (measurableSet_eq_fun mf measurable_const).compl
  have dD : ∀ᵐ z ∂L.μ.map L.Γ, z ∈ D := by
    rw [← hf,ae_withDensity_iff mf]
    exact ae_of_all _ fun _ h => h
  have ac : L.μ.map L.Γ ≪ volume :=
    (Measure.absolutelyContinuous_of_le L.bound).trans Measure.smul_absolutelyContinuous
  have ok (n : ℕ) := fill (mD.inter (measurableSet_closedBall
    (x := (0 : Pt)) (ε := (n:ℝ))))
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  filter_upwards [dD,ac.ae_le (ae_all_iff.mpr ok)] with z az tz
  intro C o Q cq sub l lp hl S fd no
  obtain ⟨N,hN⟩ := exists_nat_gt (Dist.dist z 0)
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have sr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨t,ht,e⟩ := tz N ⟨az,hN.le⟩ cq sub hr sr
  have hh : Tendsto (r ∘ t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr.comp ht.tendsto_atTop,Eventually.of_forall fun n => hr (t n)⟩
  let B := fun n => {x | z+r (t n) • (x-o) ∈ D}
  have q : volume Q - l < volume.restrict Q univ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.sub_lt_self cq.measure_lt_top.ne (lp.trans hl).ne' lp.ne'
  have b : ∀ᶠ n in atTop, volume Q - l < volume.restrict Q (B n) :=
    beat q (e.mono fun _ h => h.mono fun _ t => t.1)
  have dif (P) (hp : P ∈ S) : ∀ᵐ w ∂volume, w ∈ D → E.G w ≠ P (E.ψ w) := by
    have a : ∀ᵐ y ∂L.μ, E.G (L.Γ y) ≠ P (move (L.x y.1) (L.y y.1) (L.s y.1 y.2)) := by
      rw [ae_iff]
      simp only [not_not]
      exact nonpos_iff_eq_zero.mp (not_lt.mp (no P hp))
    have v : ∀ᵐ w ∂L.μ.map L.Γ, E.G w ≠ P (E.ψ w) := by
      refine (ae_map_iff L.gm.aemeasurable
        (measurableSet_eq_fun E.gm (P.continuous.measurable.comp E.pm)).compl).mpr ?_
      filter_upwards [a,E.coord] with i hi he
      simpa only [Function.comp_apply,he] using hi
    rw [← hf,ae_withDensity_iff mf] at v
    exact v
  obtain ⟨k,hk⟩ := eventually_atTop.mp (b.and (hh.eventually C.pos))
  refine ⟨fun n => r (t (n+k)),fun _ => hr _,(sr.comp ht.tendsto_atTop).comp
    (tendsto_add_atTop_nat k),fun n => (hk (n+k) (Nat.le_add_left _ _)).2,?_⟩
  intro n
  by_contra! bad
  obtain ⟨P,hP,large⟩ := exact_of_zero E S z o Q l _ hl cq bad
  let Z := Motion.focus z o r hr (t (n+k))
  have lt : l ≤ volume.restrict Q (B (n+k))ᶜ := by
    refine large.trans (measure_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae (Z.qmw.ae (dif P hP))] with x hx
    exact fun u v => hx v u
  have m : MeasurableSet (B (n+k)) := mD.preimage Z.mw
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact cq.measure_lt_top⟩
  rw [measure_compl m (measure_ne_top _ _),Measure.restrict_apply_univ] at lt
  have c := (hk (n+k) (Nat.le_add_left _ _)).1
  have le : volume.restrict Q (B (n+k)) ≤ volume Q :=
    (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)
  exact (not_lt.mpr lt) (ENNReal.sub_lt_of_sub_lt le (Or.inl cq.measure_lt_top.ne) c)

/-- Both exits for the same physical transport. The inhomogeneous
conclusion holds also for U=0; in that case the additional conclusion
is exact agreement with one fixed fit at positive original mass. -/
theorem resolution :
    ∀ᵐ z ∂L.μ.map L.Γ, ∀ C : Chart Φ z, ∀ {o : Pt} {Ω Q : Set Pt} {w h : ℝ},
      0 ≤ w → 0 ≤ h → IsOpen Ω → rect w h ⊆ Ω → Ω ⊆ Metric.closedBall o 1 →
      Convex ℝ Q → IsCompact Q → Q ⊆ interior (rect w h) →
      (∀ᵐ x ∂Mom101.area Q, x ∈ interior Q) → (interior Q)ᶜ.Nonempty →
      (interior Q).Nonempty →
      (∀ t : ℝ, L.physical.base z {i | L.x i = t} = 0) →
      Spans (L.physical.base z) E.F →
      ∀ (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S],
      Stable (S : Set C(Pt,W)) →
      (∀ P ∈ S, ∀ a t,
        E.F a (P (move (L.x a) (L.y a) t)) = E.F a (P (move (L.x a) (L.y a) 0))) →
      ∀ (P : Submodule ℝ (Pt → W)) [FiniteDimensional ℝ P],
        KernelRule Q (L.physical.base z) (fun a => C.M.symm (axis (L.x a))) E.F E.U P →
        (∀ p ∈ P, ∃ q ∈ S, ∀ x, p x = q (C.M (x-o))) →
      (∃ B : Pt →L[ℝ] W, ∀ᵐ a ∂L.physical.base z, E.F a (B (axis (L.x a))) = E.U a) ∧
        (E.U = 0 → ∃ P ∈ S, Touch E P) := by
  classical
  filter_upwards [rigid E,positive E] with z rz pz
  intro C o Ω Q w h hw hh op ins small cv cq sub full nq ne dif sp S fS stable along P fp ker matchS
  have pq : 0 < volume Q :=
    (isOpen_interior.measure_pos volume ne).trans_le (measure_mono interior_subset)
  obtain ⟨l,lp,hl⟩ := exists_between pq
  have a (r : ℕ → ℝ) := rz C hw hh op ins small cv cq sub full nq ne dif sp S stable along P ker matchS lp hl (r := r)
  by_cases u : E.U = 0
  · refine ⟨⟨0,ae_of_all _ fun x => by simp [u]⟩,fun _ => ?_⟩
    by_contra! no
    obtain ⟨r,hr,sr,hc,b⟩ := pz C cq (sub.trans (interior_subset.trans
      (ins.trans small))) lp hl S no
    exact (a r hr sr hc (fun _ => b)).1 u
  · let r := fun n : ℕ => 1 / ((n:ℝ)+1)
    have hr (n) : 0 < r n := by unfold r; positivity
    have sr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have t : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨sr,Eventually.of_forall hr⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp (t.eventually C.pos)
    exact ⟨(a (r := fun n => r (n+k)) (fun n => hr _) (sr.comp (tendsto_add_atTop_nat k))
      (fun n => hk _ (Nat.le_add_left _ _)) (fun e => False.elim (u e))).2,
      fun e => False.elim (u e)⟩

end Pool
end Sight
end
end Rect101.Shift.Cut

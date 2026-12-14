import RectPlateau101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}
namespace Pool
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} (E : Equation L W)

def Touch (P : C(Pt,W)) :=
  0 < L.μ {i | E.G (L.Γ i) = P (move (L.x i.1) (L.y i.1) (L.s i.1 i.2))}
def trials (S : Submodule ℝ C(Pt,W)) (z o : Pt) (Q : Set Pt) (l : ENNReal)
    (ρ : ℝ) : Set ℝ := {u | 0 ≤ u ∧ ∃ P ∈ S, l ≤ volume.restrict Q (hit E z o ρ P u)}
def radius (S : Submodule ℝ C(Pt,W)) (z o : Pt) (Q : Set Pt) (l : ENNReal)
    (ρ : ℝ) : ℝ := sInf (trials E S z o Q l ρ)
omit [BorelSpace A] [CompactSpace A] [Nonempty A] [SecondCountableTopology A]
    [ProperSpace W] [BorelSpace W] in
theorem trial_exists (S : Submodule ℝ C(Pt,W)) (z o : Pt) (Q : Set Pt)
    (l : ENNReal) (ρ : ℝ) (hl : l < volume Q) {u : ℝ}
    (h : radius E S z o Q l ρ < u) :
    ∃ P ∈ S, l ≤ volume.restrict Q (hit E z o ρ P u) := by
  have ne : (trials E S z o Q l ρ).Nonempty := by
    have q : ∀ᵐ x ∂volume.restrict Q, ∀ᶠ n : ℕ in atTop, x ∈ hit E z o ρ 0 (n:ℝ) :=
      ae_of_all _ fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨n,hn⟩ := (beat (by rwa [Measure.restrict_apply_univ]) q (l:=l)).exists
    exact ⟨n,Nat.cast_nonneg n,0,S.zero_mem,hn.le⟩
  obtain ⟨v,⟨_,P,hp,m⟩,d⟩ := exists_lt_of_csInf_lt ne h
  exact ⟨P,hp,m.trans (measure_mono (fun _ hx => le_trans hx d.le))⟩
omit [BorelSpace A] [CompactSpace A] [Nonempty A] [SecondCountableTopology A]
    [ProperSpace W] [BorelSpace W] in
theorem comparison (S : Submodule ℝ C(Pt,W)) (z o : Pt) (Q : Set Pt) (l : ENNReal)
    (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) {P : C(Pt,W)} (hp : P ∈ S)
    (a : l ≤ volume.restrict Q (hit E z o ρ P u)) :
    radius E S z o Q l ρ ≤ u :=
  csInf_le ⟨0, fun _ b => b.1⟩ (show u ∈ trials E S z o Q l ρ from ⟨hu,P,hp,a⟩)
omit [BorelSpace A] [CompactSpace A] [Nonempty A] [SecondCountableTopology A] in
theorem exact_of_zero (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S]
    (z o : Pt) (Q : Set Pt) (l : ENNReal) (ρ : ℝ) (hl : l < volume Q)
    (cq : IsCompact Q) (bad : radius E S z o Q l ρ ≤ 0) :
    ∃ P ∈ S, l ≤ volume.restrict Q {x |
      E.G (z+ρ • (x-o)) = P (E.ψ (z+ρ • (x-o)))} := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact cq.measure_lt_top⟩
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  let f : Pt → Pt := fun x => z+ρ • (x-o)
  have mf : Measurable f := by unfold f; fun_prop
  let a : S →ₗ[ℝ] Pt → W := {
    toFun := fun P x => P.val (E.ψ (f x))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have h (n : ℕ) := trial_exists E S z o Q l ρ hl
    (bad.trans_lt (show 0 < δ n by unfold δ; positivity))
  choose P hp hP using h
  let u := fun n => (⟨P n,hp n⟩ : S)
  have meas (n) : MeasurableSet (hit E z o ρ (P n) (δ n)) :=
    measurableSet_le ((E.gm.comp mf).sub ((P n).continuous.measurable.comp (E.pm.comp mf))).norm
      measurable_const
  obtain ⟨v,t⟩ := Plateau.attained a (E.G ∘ f) u (volume.restrict Q)
    tendsto_one_div_add_atTop_nhds_zero_nat meas hP
  exact ⟨v.val,v.property,t⟩
end Pool
end Sight
end
end Rect101.Shift.Cut

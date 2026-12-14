import EscapeDensity101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

theorem ae_step (d : Pt) {P : Set Pt} (p : ∀ᵐ z : Pt ∂volume, z ∈ P) :
    ∀ᵐ z : Pt ∂volume, ∀ᵐ t : ℝ ∂volume, z + t • d ∈ P := by
  obtain ⟨B,h,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp p)
  have a : ∀ᵐ z : Pt ∂volume, z ∉ B := by
    rw [ae_iff]
    simpa using n
  have b : ∀ᵐ z : Pt ∂volume, ∀ᵐ t : ℝ ∂volume, z + t • d ∉ B := by
    apply (Measure.ae_ae_comm (p := fun z : Pt => fun t : ℝ => z + t • d ∉ B) (m.compl.preimage
      (show Measurable (fun z : Pt × ℝ => z.1 + z.2 • d) by fun_prop))).mpr
    exact Eventually.of_forall fun t => (quasiMeasurePreserving_add_right volume (t • d)).ae a
  exact b.mono fun _ hz => hz.mono fun _ ht => by_contra fun hn => ht (h hn)

theorem stable {P : Set Pt} {v : I → Pt} (p : ∀ᵐ z : Pt ∂volume, z ∈ P) :
    ∃ A : Set Pt, A ⊆ P ∧ (∀ᵐ z : Pt ∂volume, z ∈ A) ∧
      ∀ z ∈ A, ∀ i, ∀ᵐ t : ℝ ∂volume, z + t • v i ∈ A := by
  let B : ℕ → Set Pt := Nat.rec P (fun _ J => {z | ∀ i, ∀ᵐ t : ℝ ∂volume, z + t • v i ∈ J})
  have h (n) : ∀ᵐ z : Pt ∂volume, z ∈ B n := by
    induction n with
    | zero => exact p
    | succ n H => exact ae_all_iff.mpr (fun i => ae_step (v i) H)
  refine ⟨⋂ n, B n,iInter_subset B 0,?_,?_⟩
  · exact (ae_all_iff.mpr h).mono fun _ hz => mem_iInter.mpr hz
  intro z hz i
  have a (n : ℕ) : ∀ᵐ t : ℝ ∂volume, z + t • v i ∈ B n := mem_iInter.mp hz (n+1) i
  exact (ae_all_iff.mpr a).mono fun _ ht => mem_iInter.mpr ht

def Flow (Q B : Set Pt) (v : I → Pt) :=
  ∃ P : Set Pt, (∀ᵐ z ∂area Q, z ∈ P) ∧
    ∀ z ∈ P, z ∈ B → ∃ i, ∀ t : ℝ, z + t • v i ∈ P → z + t • v i ∈ B

theorem Flow.sweep {B : Set Pt} (cv : Convex ℝ Q) (cp : IsCompact Q)
    (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (m : MeasurableSet B) (h : ∀ i j, Cross (v i) (w j))
    (f : Flow Q B v) (g : Flow Q B w) (e : area Q (Q \ B) ≠ 0) :
    ∀ᵐ z ∂area Q, z ∉ B := by
  obtain ⟨P,p,f⟩ := f
  obtain ⟨R,u,g⟩ := g
  let L := {z : Pt | z ∈ Q → z ∈ P ∧ z ∈ R}
  have a : ∀ᵐ z : Pt ∂volume, z ∈ L :=
    (ae_restrict_iff' cp.measurableSet).mp (p.and u)
  obtain ⟨A,al,ha,st⟩ := stable (v := Sum.elim v w) a
  let S := interior Q ∩ A ∩ B
  have su : S ⊆ Q := (inter_subset_left.trans inter_subset_left).trans interior_subset
  have cp' : IsCompact (closure S) :=
    cp.of_isClosed_subset isClosed_closure (closure_minimal su cp.isClosed)
  have r : Rays (interior Q) S v := by
    rintro z ⟨⟨zq,za⟩,zb⟩
    obtain ⟨i,hi⟩ := f z (al za (interior_subset zq)).1 zb
    exact ⟨i,(st z za (.inl i)).mono fun t ht u => ⟨⟨u,ht⟩,hi t (al ht (interior_subset u)).1⟩⟩
  have s : Rays (interior Q) S w := by
    rintro z ⟨⟨zq,za⟩,zb⟩
    obtain ⟨j,hj⟩ := g z (al za (interior_subset zq)).2 zb
    exact ⟨j,(st z za (.inr j)).mono fun t ht u => ⟨⟨u,ht⟩,hj t (al ht (interior_subset u)).2⟩⟩
  filter_upwards [full,ae_restrict_of_ae ha] with z hq hz hb
  have dense := r.fill isOpen_interior cv.interior.isPreconnected cp' h s
    ⟨z,hq,⟨hq,hz⟩,hb⟩ (cp.measurableSet.inter m)
    (show S ⊆ Q ∩ B from fun _ a => ⟨su a,a.2⟩)
    (ne_top_of_le_ne_top cp.measure_lt_top.ne (measure_mono inter_subset_left))
  apply e
  apply measure_mono_null _ (ae_iff.mp (full.and (ae_restrict_of_ae dense)))
  exact fun _ hy hh => hy.2 (hh.2 hh.1).2

end Mom101.Escape

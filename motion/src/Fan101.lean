import Array101

/-! A two-step count on the physical A,C slots of a restricted family. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
open CapBall101 (convert)
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} {E F : Finset (Quad V)} {S : Finset V}

def Link (F : Finset (Quad V)) (u : V) (e : Quad V) :=
  ∃ f ∈ F, f.a = u ∧ f.c = e.c
def fan (F : Finset (Quad V)) (u : V) := F.filter (Link F u)

theorem fan_size (h : Unique F Quad.a Quad.c) (pos : S.Nonempty)
    (ma : ∀ e ∈ F, e.a ∈ S) (mc : ∀ e ∈ F, e.c ∈ S) :
    ∃ u ∈ S, F.card^2 ≤ S.card^2 * (fan F u).card := by
  let fiber := fun v : V => F.filter fun e => e.c = v
  let d := fun v => (fiber v).card
  have map : Set.MapsTo Quad.c (F : Set (Quad V)) S := fun _ he => mc _ he
  have len : F.card = ∑ v ∈ S, d v := Finset.card_eq_sum_card_fiberwise map
  have paths : (∑ v ∈ S, d v ^ 2) = ∑ e ∈ F, d e.c := by
    rw [← Finset.sum_fiberwise_of_maps_to map (fun e => d e.c)]
    apply Finset.sum_congr rfl
    intro v _
    have w : (∑ e ∈ fiber v, d e.c) = ∑ _e ∈ fiber v, d v :=
      Finset.sum_congr rfl (fun e he => congrArg d (Finset.mem_filter.mp he).2)
    rw [pow_two]
    exact (by simpa [d] using w.symm)
  have col (e : Quad V) : d e.c = ∑ u ∈ S, if Link F u e then 1 else 0 := by
    have inj : Set.InjOn Quad.a (fiber e.c : Set (Quad V)) := by
      intro a ha b hb eqn
      obtain ⟨pa,qa⟩ := Finset.mem_filter.mp ha
      obtain ⟨pb,qb⟩ := Finset.mem_filter.mp hb
      exact h _ pa _ pb eqn (qa.trans qb.symm)
    have eqn : (fiber e.c).image Quad.a = S.filter (fun u => Link F u e) := by
      ext u
      constructor
      · intro g
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp g
        obtain ⟨a,b⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨ma _ a,f,a,rfl,b⟩
      · intro g
        obtain ⟨_,f,hf,h1,h2⟩ := Finset.mem_filter.mp g
        exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,h2⟩,h1⟩
    rw [← Finset.card_filter,← eqn,Finset.card_image_of_injOn inj]
  simp_rw [col] at paths
  rw [Finset.sum_comm] at paths
  simp_rw [← Finset.card_filter] at paths
  have cs : (∑ v ∈ S, d v)^2 ≤ S.card * ∑ v ∈ S, d v^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => 1) d
  rw [← len,paths] at cs
  obtain ⟨u,hu,hi⟩ := Finset.exists_max_image S (fun u => (fan F u).card) pos
  refine ⟨u,hu,cs.trans ?_⟩
  have a := Finset.sum_le_card_nsmul S (fun u => (fan F u).card) _ hi
  rw [smul_eq_mul] at a
  rw [pow_two,mul_assoc]
  exact Nat.mul_le_mul_left _ a

/-- Labels may repeat as often as desired. It suffices that an A vertex
and a C label determine an auxiliary identifier (e.g. a limiting line). -/
structure Code (E : Finset (Quad V)) (tag : Quad V → Line) where
  p : V → ℝ
  q : V → ℝ
  z : V → ℝ
  exact_sum : ∀ e ∈ E, p e.a + q e.b = z e.c
  identify : ∀ e ∈ E, ∀ f ∈ E, e.a = f.a → z e.c = z f.c → tag e = tag f

theorem gap (F : Finset (Quad V)) (z : V → ℝ)
    (inj : ∀ e ∈ F, ∀ f ∈ F, z e.c = z f.c → e.c = f.c) :
    ∃ δ : ℝ, 0 < δ ∧ Geometric101.Spaced F.toList convert z δ := by
  let T := (F ×ˢ F).filter fun p => p.1.c ≠ p.2.c
  let b : Quad V × Quad V → ℝ := fun p => |z p.1.c-z p.2.c|
  rcases T.eq_empty_or_nonempty with a|a
  · refine ⟨1,one_pos,?_⟩
    intro e he f hf ne
    have h : (e,f) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_toList.mp he,Finset.mem_toList.mp hf⟩,ne⟩
    simp [a] at h
  obtain ⟨⟨e,f⟩,h,m⟩ := T.exists_min_image b a
  obtain ⟨r,d⟩ := Finset.mem_filter.mp h
  obtain ⟨he,hf⟩ := Finset.mem_product.mp r
  refine ⟨_,abs_pos.mpr (sub_ne_zero.mpr (fun q => d (inj _ he _ hf q))),?_⟩
  intro i hi j hj ne
  exact m (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_toList.mp hi,Finset.mem_toList.mp hj⟩,ne⟩)

end
end Array101
#print axioms Array101.fan_size


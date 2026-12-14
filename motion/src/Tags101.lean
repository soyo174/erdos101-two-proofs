import Fan101

/-! A family admitting an additive code uses few auxiliary lines. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
open CapBall101 (convert)
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} {E F : Finset (Quad V)} {tag : Quad V → Line}

theorem code_few (V : Type) (J : ℕ) :
    ∃ N : ℕ, ∀ (E : Finset (Quad V)) (tag : Quad V → Line),
      Valid E → N ≤ (vert E).card → Code E tag →
      J*(E.image tag).card ≤ (vert E).card^2 := by
  obtain ⟨N,run⟩ := Geometric101.strips V (J^2) 0
  refine ⟨N+1,?_⟩
  intro E tag v n code
  have surj : Set.SurjOn tag (E : Set (Quad V)) (E.image tag) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨e,he,rfl⟩
  obtain ⟨F,sub,inj,eqn⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ surj
  have ss : F ⊆ E := sub
  have ma (e) (he : e ∈ F) := Finset.mem_toList.mp (ends (ss he)).1
  have mc (e) (he : e ∈ F) := Finset.mem_toList.mp (ends (ss he)).2.2.1
  obtain ⟨u,_,big⟩ := fan_size (v.simple.ac.sub ss) (Finset.card_pos.mp (by omega)) ma mc
  have sub' : fan F u ⊆ E := fun _ h => ss (Finset.mem_filter.mp h).1
  obtain ⟨δ,dp,gap'⟩ := gap (fan F u) code.z (by
    intro e he f hf z
    obtain ⟨_,i,hi,ia,ic⟩ := Finset.mem_filter.mp he
    obtain ⟨_,j,hj,ja,jc⟩ := Finset.mem_filter.mp hf
    have ee := inj hi hj (code.identify _ (ss hi) _ (ss hj)
      (ia.trans ja.symm) (by rwa [ic,jc]))
    exact ic.symm.trans ((congrArg Quad.c ee).trans jc))
  obtain ⟨Y,g,t⟩ := v
  have q : (fan F u).toList ⊆ E.toList :=
    fun _ h => Finset.mem_toList.mpr (sub' (Finset.mem_toList.mp h))
  have a : FrameGraph (vert E).toList (fan F u).toList Y :=
    ⟨⟨g.g.points,fun _ h => g.g.properE _ (q h),fun _ h => g.g.vertices _ (q h)⟩,
      fun _ h => g.col _ (q h),g.nv,Finset.nodup_toList _,fun _ h _ k => g.uq _ (q h) _ (q k),
      fun _ h _ k => g.apart _ (q h) _ (q k)⟩
  have small := run (q:=convert) (a:=code.p) (b:=code.q) (x:=code.z)
    (by rw [Finset.length_toList];omega : N ≤ (vert E).toList.length) a t
    (fun e he => ⟨CapBall101.convert_distinct (a.g.properE e he),fun _ h => h⟩) dp gap'
    (fun e he => by
      simp only [convert,code.exact_sum e (sub' (Finset.mem_toList.mp he)),sub_self,
        abs_zero,Nat.cast_zero,zero_mul,le_refl])
  rw [Finset.length_toList,Finset.length_toList] at small
  rw [← eqn,Finset.card_image_of_injOn inj]
  have z : (J*F.card)^2 ≤ ((vert E).card^2)^2 := by
    calc
      _ = J^2*F.card^2 := mul_pow _ _ _
      _ ≤ J^2*((vert E).card^2*(fan F u).card) := Nat.mul_le_mul_left _ big
      _ = (vert E).card^2*(J^2*(fan F u).card) := by ring
      _ ≤ (vert E).card^2*(vert E).card^2 := Nat.mul_le_mul_left _ small.le
      _ = _ := (sq _).symm
  by_contra! gt
  exact z.not_gt (Nat.pow_lt_pow_left gt (by decide))

end
end Array101
#print axioms Array101.code_few


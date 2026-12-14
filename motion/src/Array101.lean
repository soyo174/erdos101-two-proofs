import CrossMass101

/-! A finite four-partite system with a physical (no-five) witness. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type}
abbrev Edge (V : Type) := Quad V
abbrev Role (V : Type) := Quad V → V
variable {E F : Finset (Quad V)} {r s : Role V}

def vert (E : Finset (Quad V)) :=
  E.image Quad.a ∪ E.image Quad.b ∪ E.image Quad.c ∪ E.image Quad.d

def size (E : Finset (Quad V)) (r : Role V) := ((E.image r).card:ℝ)

def area (E : Finset (Quad V)) : ℝ :=
  Real.sqrt (size E Quad.a * size E Quad.b * size E Quad.c * size E Quad.d)

def Valid (E : Finset (Quad V)) :=
  ∃ Y : V → XYZ → ℝ, FrameGraph (vert E).toList E.toList Y ∧ ThinLines (vert E).toList Y

theorem ends {e : Quad V} (h : e ∈ E) :
    e.a ∈ (vert E).toList ∧ e.b ∈ (vert E).toList ∧
    e.c ∈ (vert E).toList ∧ e.d ∈ (vert E).toList := by
  simp only [Finset.mem_toList,vert,Finset.mem_union]
  exact ⟨.inl (.inl (.inl (Finset.mem_image_of_mem _ h))),
    .inl (.inl (.inr (Finset.mem_image_of_mem _ h))),
    .inl (.inr (Finset.mem_image_of_mem _ h)),.inr (Finset.mem_image_of_mem _ h)⟩

theorem vert_mono (h : F ⊆ E) : vert F ⊆ vert E := by
  unfold vert
  have u (r : Role V) : F.image r ⊆ E.image r := by
    intro z hz
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ (h m)
  exact Finset.union_subset_union (Finset.union_subset_union
    (Finset.union_subset_union (u _) (u _)) (u _)) (u _)

theorem valid_of {S : List V} {G : List (Quad V)} {Y : V → XYZ → ℝ}
    (g : FrameGraph S G Y) (thin : ThinLines S Y) (hs : ∀ i ∈ vert F, i ∈ S)
    (he : ∀ e ∈ F, e ∈ G) : Valid F := by
  have sv : (vert F).toList ⊆ S := fun _ h => hs _ (Finset.mem_toList.mp h)
  have se : F.toList ⊆ G := fun _ h => he _ (Finset.mem_toList.mp h)
  have pt : DistinctPoints (vert F).toList Y :=
    ⟨fun i hi => g.g.points.nz i (sv hi),
     fun i hi j hj => g.g.points.distinct i (sv hi) j (sv hj)⟩
  refine ⟨Y,⟨⟨pt,fun _ h => g.g.properE _ (se h),fun _ h => ends (Finset.mem_toList.mp h)⟩,
    fun _ h => g.col _ (se h),Finset.nodup_toList _,Finset.nodup_toList _,
    fun _ h _ k => g.uq _ (se h) _ (se k),fun _ h _ k => g.apart _ (se h) _ (se k)⟩,?_⟩
  intro i hi j hj ne
  exact (CapAD101.mass_subset (Finset.nodup_toList _) (fun _ h => sv h) _).trans
    (thin _ (sv hi) _ (sv hj) ne)

theorem Valid.sub (v : Valid E) (h : F ⊆ E) : Valid F := by
  obtain ⟨_,g,t⟩ := v
  exact valid_of g t (fun _ a => Finset.mem_toList.mpr (vert_mono h a))
    (fun _ b => Finset.mem_toList.mpr (h b))

def Unique (E : Finset (Quad V)) (r s : Role V) :=
  ∀ e ∈ E, ∀ f ∈ E, r e = r f → s e = s f → e = f

structure Simple (E : Finset (Quad V)) : Prop where
  ab : Unique E Quad.a Quad.b
  ac : Unique E Quad.a Quad.c
  ad : Unique E Quad.a Quad.d
  bc : Unique E Quad.b Quad.c
  bd : Unique E Quad.b Quad.d
  cd : Unique E Quad.c Quad.d

theorem Valid.simple (h : Valid E) : Simple E := by
  obtain ⟨_,g,_⟩ := h
  have u (r s : Role V) (link : ∀ e, (r e,s e) ∈ CapAD101.edges e) : Unique E r s := by
    intro e he f hf x y
    exact g.uq _ (Finset.mem_toList.mpr he) _ (Finset.mem_toList.mpr hf) _ (link e)
      (by rw [x,y];exact link f)
  constructor <;> apply u <;> intro e <;> simp [CapAD101.edges]

theorem Unique.flip (h : Unique E r s) : Unique E s r :=
  fun _ he _ hf i j => h _ he _ hf j i

theorem Unique.sub (h : Unique E r s) (g : F ⊆ E) : Unique F r s :=
  fun _ he _ hf => h _ (g he) _ (g hf)

theorem Unique.count (h : Unique E r s) : E.card ≤ (E.image r).card * (E.image s).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun e => (r e,s e))
  · intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he,Finset.mem_image_of_mem _ he⟩
  · intro e he f hf eqn
    exact h _ he _ hf (Prod.mk.inj eqn).1 (Prod.mk.inj eqn).2

theorem Unique.bound (h : Unique E r s) : (E.card:ℝ) ≤ size E r * size E s := by
  unfold size
  exact_mod_cast h.count

theorem base (E : Finset (Quad V)) (r : Role V) : 0 ≤ size E r := by unfold size;positivity

theorem pos (p : E.Nonempty) (r : Role V) : 0 < size E r := by
  unfold size
  exact_mod_cast Finset.card_pos.mpr (p.image r)

theorem area_sq (E : Finset (Quad V)) :
    area E ^ 2 = size E Quad.a * size E Quad.b * size E Quad.c * size E Quad.d := by
  unfold area size
  rw [Real.sq_sqrt (by positivity)]

theorem apos (p : E.Nonempty) : 0 < area E :=
  Real.sqrt_pos_of_pos (mul_pos (mul_pos (mul_pos (pos p _) (pos p _)) (pos p _)) (pos p _))

theorem nonneg (E : Finset (Quad V)) : 0 ≤ area E := Real.sqrt_nonneg _

theorem Simple.bound (h : Simple E) : (E.card:ℝ) ≤ area E := by
  have a := mul_le_mul h.ab.bound h.cd.bound (Nat.cast_nonneg _)
    (mul_nonneg (base _ _) (base _ _))
  rw [← sq,←mul_assoc,←area_sq] at a
  exact le_of_sq_le_sq a (nonneg _)

end
end Array101
#print axioms Array101.Simple.bound


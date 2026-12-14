import Drawing101

/-! Positive weight cannot concentrate in a non-collinear drawing of an optimal family. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2700000
variable {V : Type} {E : Finset (Quad V)} {β ε : ℝ} {l : Line} {x y : V → ℝ}

def prod (E : Finset (Quad V)) (x y : V → ℝ) (l : Line) :=
  inside E Quad.a x y l * inside E Quad.b x y l *
    inside E Quad.c x y l * inside E Quad.d x y l

private theorem first {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) : a*b*c*d ≤ a := by
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha.1 hb.1) hc.1) hd.2).trans
    ((mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) hc.2).trans (mul_le_of_le_one_right ha.1 hb.2))

theorem bounds (p : E.Nonempty) (l : Line) (x y : V → ℝ) :
    prod E x y l ≤ inside E Quad.a x y l ∧ prod E x y l ≤ inside E Quad.b x y l ∧
    prod E x y l ≤ inside E Quad.c x y l ∧ prod E x y l ≤ inside E Quad.d x y l := by
  have a := in_bounds p Quad.a x y l
  have b := in_bounds p Quad.b x y l
  have c := in_bounds p Quad.c x y l
  have d := in_bounds p Quad.d x y l
  unfold prod
  exact ⟨first a b c d,(le_of_eq (by ring)).trans (first b a c d),
    (le_of_eq (by ring)).trans (first c a b d),(le_of_eq (by ring)).trans (first d a b c)⟩

theorem Drawing.light (P : Drawing E) (h : Large E β) (o : Optimal E β)
    (p : 0 < ε) (b : 1280*ε < β^2) (l : Line) : prod E P.x P.y l < 1 - 320*ε := by
  by_contra! ge
  obtain ⟨a,j,k,_⟩ := bounds h.nz l P.x P.y
  have ac := P.ab.thenSep P.bc (h.nz.image Quad.b)
  have g := h.simple
  obtain ⟨z,m,out⟩ := P.spread l
  simp only [vert,Finset.mem_union] at m
  rcases m with ((u|u)|u)|u
  · exact out (no_escape h o p b factor_a g.ab g.ac h.ab h.ac (ge.trans j) (ge.trans k)
      P.bc P.tag (fun e he => ⟨(P.inc e he).1,(P.inc e he).2.1,(P.inc e he).2.2.1⟩) z u)
  · exact out (no_escape h o p b factor_b g.ab.flip g.bc h.ab.flip h.bc (ge.trans a) (ge.trans k)
      ac P.tag (fun e he => ⟨(P.inc e he).2.1,(P.inc e he).1,(P.inc e he).2.2.1⟩) z u)
  · exact out (no_escape h o p b factor_c g.ac.flip g.bc.flip h.ac.flip h.bc.flip
      (ge.trans a) (ge.trans j) P.ab P.tag
      (fun e he => ⟨(P.inc e he).2.2.1,(P.inc e he).1,(P.inc e he).2.1⟩) z u)
  · exact out (no_escape h o p b factor_d g.ad.flip g.bd.flip h.ad.flip h.bd.flip
      (ge.trans a) (ge.trans j) P.ab P.tag
      (fun e he => ⟨(P.inc e he).2.2.2,(P.inc e he).1,(P.inc e he).2.1⟩) z u)

def Drawing.all (P : Drawing E) :=
  ((vert E ×ˢ vert E).image (fun z => join P.x P.y z.1 z.2)) ∪ E.image P.tag

theorem Drawing.contains (P : Drawing E) : complete P.all (vert E) P.x P.y := by
  intro i hi j hj _
  exact Finset.mem_union.mpr (.inl
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩))

theorem Drawing.deficit (P : Drawing E) (h : Large E β) (o : Optimal E β)
    (p : 0 < ε) (s : ε ≤ 1/200) (b : 1280*ε < β^2) (w : Line → ℝ)
    (pw : ∀ l ∈ P.all, 0 ≤ w l)
    (dom : ∀ l ∈ P.all, w l ^ 2 ≤ prod E P.x P.y l) :
    ∑ l ∈ P.all, w l < 1 - ε^2/2 := by
  by_contra! ge
  have full : Full P.all w ε := ⟨p,s,pw,ge⟩
  obtain ⟨l,hl,a⟩ := Split101.concentration (h.nz.image _) (h.nz.image _)
    (h.nz.image _) (h.nz.image _) P.ab P.bc P.cd P.contains full dom
  linarith only [P.light h o p b l,dom l hl,a,sq_nonneg (w l-1)]

end
end Array101
#print axioms Array101.Drawing.deficit


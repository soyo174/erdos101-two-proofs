import HolonomyCubic101
/- An actual four-cycle: two distinct C labels, a hub, a new endpoint and
four distinct row indices. The C weights at a hub are canonical. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 1100000
variable {V E K : Type} {r : Row V E} {s : List V} {t l : List E}
  {u i : V} {e f p q : E}

def Over (r : Row V E) (t : List E) (u : V) (p e : E) :=
  p ∈ t ∧ r.A p = u ∧ r.C p = r.C e

def Spoke (r : Row V E) (t : List E) (u : V) (e : E) :=
  r.A e ≠ u ∧ ∃ p, Over r t u p e

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {x w : V → K} {η : K}

def Centered (r : Row V E) (t : List E) (x w : V → K) (u : V) :=
  (∀ i, 0 < w i) ∧ ∀ p ∈ t, r.A p = u →
    w (r.C p)*(x (r.C p)-x (r.B p)) = x (r.B p)-x (r.A p)

theorem centered (gap : Gap r t x) (ac : PairWise r t r.A) (u : V) :
    ∃ w, Centered r t x w u := by
  let has := fun i => ∃ f ∈ t, r.A f = u ∧ r.C f = i
  let W := fun f => (x (r.B f)-x (r.A f))/(x (r.C f)-x (r.B f))
  let w := fun i => if h : has i then W h.choose else 1
  have prod (f : E) (m : f ∈ t) : W f*(x (r.C f)-x (r.B f)) = x (r.B f)-x (r.A f) :=
    Field.div_mul_cancel (by have := gap f m f m; grind)
  have pos (f : E) (m : f ∈ t) : 0 < W f := by
    have eq := prod f m
    have rhs := gap f m f m
    by_cases h : W f ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right h
        (show 0 ≤ x (r.C f)-x (r.B f) by grind)
      grind
    · grind
  have wp (i : V) : 0 < w i := by
    unfold w
    split
    · rename_i h; exact pos _ h.choose_spec.1
    · exact OrderedRing.zero_lt_one
  refine ⟨w,wp,?_⟩
  intro p hp pu
  have h : has (r.C p) := ⟨p,hp,pu,rfl⟩
  have wq : w (r.C p) = W h.choose := dif_pos h
  have q := ac _ h.choose_spec.1 _ hp (h.choose_spec.2.1.trans pu.symm) h.choose_spec.2.2
  rw [wq,q]
  exact prod _ hp

theorem one_mul {a b : K} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a*b := by
  have := OrderedRing.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by grind)
  grind

theorem via (gap : Gap r t x) (cal : Centered r t x w u) (he : e ∈ t)
    (hi : Stem r i e) (ov : Over r t u p e) :
    ∃ P Q, Trace r [p,e] u i [u,r.C e] P Q ∧
      eval x P = report r x w i e * eval x Q ∧ 1 ≤ eval x P ∧ 1 ≤ eval x Q := by
  obtain ⟨m,pu,pc⟩ := ov
  have leg := Leg.ac (r:=r) (t:=[p,e]) p (by simp)
  have wq := cal.2 p m pu
  rw [pu,pc] at leg wq
  have d := gap p m p m
  rw [pu,pc] at d
  have l := gap e he e he
  have n : r.A e ≠ r.B e := by grind
  have k := report_mul (i:=i) gap he w
  rcases hi with rfl|rfl
  · refine ⟨_,_,.cons leg (.cons (.ca e (by simp)) (.nil _)),?_,?_,?_⟩
    · simp only [eval]
      rw [if_pos rfl] at k
      grind
    · simp only [eval,Semiring.mul_one]
      exact one_mul (by grind) (by grind)
    · simp only [eval,Semiring.mul_one]
      exact one_mul (by grind) (by grind)
  · refine ⟨_,_,.cons leg (.cons (.cb e (by simp)) (.nil _)),?_,?_,?_⟩
    · simp only [eval]
      rw [if_neg n] at k
      grind
    · simp only [eval,Semiring.mul_one]
      exact one_mul (by grind) (by grind)
    · simp only [eval,Semiring.mul_one]
      exact one_mul (by grind) (by grind)

theorem certify {a b c d v j : K} (ep : 0 ≤ η) (ap : 1 ≤ a) (bp : 1 ≤ b)
    (cp : 1 ≤ c) (dp : 1 ≤ d) (av : a = v*b) (cj : c = j*d)
    (h : Box η (a*d-b*c)) : Close η v j := by
  have estimate {a b c d v j : K} (bp : 1 ≤ b) (cp : 1 ≤ c) (dp : 1 ≤ d)
      (av : a = v*b) (cj : c = j*d) (high : a*d-b*c ≤ η) : v ≤ (1+η)*j := by
    have bd : 0 < b*d := by have := one_mul bp dp; grind
    have cc := OrderedRing.mul_le_mul_of_nonneg_left (one_mul bp cp) ep
    by_cases small : v ≤ (1+η)*j
    · exact small
    · have := OrderedRing.mul_lt_mul_of_pos_right (show (1+η)*j < v by grind) bd
      rw [av,cj] at high
      rw [cj] at cc
      grind
  exact ⟨estimate bp cp dp av cj h.2,estimate dp ap bp cj av (by unfold Box at h; grind)⟩


theorem returnPath {c : V} {P Q : List (V × V)} (tr : Trace r t u i [u,c] P Q) :
    Trace r t i u [i,c] Q.reverse P.reverse := by
  cases tr with
  | cons a b =>
    cases b with
    | cons b z =>
      cases z
      exact .cons b.rev (.cons a.rev (.nil _))

def Tilt (r : Row V E) (t : List E) (x : V → K) (η : K)
    (u : V) (slot : E → V) (e f : E) :=
  e ∈ t ∧ f ∈ t ∧ slot e = slot f ∧ [u,r.C e,slot e,r.C f].Nodup ∧
    ∃ p q, Over r t u p e ∧ Over r t u q f ∧ [p,e,f,q].Nodup ∧
      ∃ P Q, Trace r [p,e,f,q] u u [u,r.C e,slot e,r.C f] P Q ∧
        ¬ Box η (eval x P - eval x Q)

theorem Far.tilt {slot : E → V} (gap : Gap r t x) (ep : 0 ≤ η)
    (cal : Centered r t x w u) (type : slot = r.A ∨ slot = r.B)
    (simple : PairWise r t slot) (he : e ∈ t) (hf : f ∈ t)
    (oe : Spoke r t u e) (of' : Spoke r t u f)
    (far : Far r x w η slot e f) : Tilt r t x η u slot e f := by
  obtain ⟨ae,p,op⟩ := oe
  obtain ⟨af,q,oq⟩ := of'
  obtain ⟨eq,miss⟩ := far
  have ne : e ≠ f := by
    intro equal
    subst f
    have d := report_pos (i:=slot e) gap cal.1 he
    have m := OrderedRing.mul_le_mul_of_nonneg_right ep (Std.le_of_lt d)
    unfold Close at miss
    grind
  have cd : r.C e ≠ r.C f := fun n => ne (simple _ he _ hf eq n)
  have a : Stem r (slot e) e := by rcases type with h|h <;> simp [Stem,h]
  have b : Stem r (slot e) f := by rw [eq]; rcases type with h|h <;> simp [Stem,h]
  have distinct : [u,r.C e,slot e,r.C f].Nodup ∧ [p,e,f,q].Nodup := by
    obtain ⟨m,mp,cp⟩ := op
    obtain ⟨n,nq,cq⟩ := oq
    have := gap p m e he
    have := gap p m f hf
    have := gap p m p m
    have := gap e he e he
    have := gap e he f hf
    have := gap f hf f hf
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  obtain ⟨P,Q,tr,val,up,vp⟩ := via gap cal he a op
  obtain ⟨M,N,back,val',uq,vq⟩ := via gap cal hf b oq
  have t1 : [p,e] ⊆ [p,e,f,q] := by intro i hi; simp at *; grind
  have t2 : [q,f] ⊆ [p,e,f,q] := by intro i hi; simp at *; grind
  have both := (tr.mono t1).join (returnPath (back.mono t2))
  refine ⟨he,hf,eq,distinct.1,p,q,op,oq,distinct.2,_,_,both,?_⟩
  rw [eval_join,eval_join,eval_rev,eval_rev]
  exact fun box => miss (certify ep up vp uq vq val val' box)

def rectangles (r : Row V E) (t : List E) (x : V → K) (η : K) (u : V) :=
  total t fun e => count t (Tilt r t x η u r.A e) + count t (Tilt r t x η u r.B e)

theorem rectangles_mass (gap : Gap r t x) (ep : 0 ≤ η)
    (D : Nat) (nd : t.Nodup) (sub : l.Sublist t) (hub : ∀ e ∈ l, Spoke r t u e)
    (ground : Ground r s t) (sa : PairWise r t r.A) (sb : PairWise r t r.B)
    (dense : s.length^2 ≤ D*l.length) (hn : 0 < s.length)
    (quiet : ∀ w : V → K, (∀ i, 0 < w i) → (8*D)^3 * agreement r s t x w η ≤ s.length^4) :
    3*s.length^3 ≤ (8*D)^2 * rectangles r t x η u := by
  obtain ⟨w,cal⟩ := centered gap sa u
  have go := separated_mass D nd sub ground sa sb dense hn (quiet _ cal.1)
  refine Nat.le_trans go (Nat.mul_le_mul_left _ ?_)
  unfold rectangles
  refine Nat.le_trans ?_ (total_sub sub _)
  refine total_mono l ?_
  intro e he
  have each (slot : E → V) (key : slot = r.A ∨ slot = r.B) (simple : PairWise r t slot) :
      count l (Far r x w η slot e) ≤ count t (Tilt r t x η u slot e) := by
    apply Nat.le_trans (count_mono (q:=Tilt r t x η u slot e) l ?_)
    · rw [count_total,count_total]
      exact total_sub sub _
    · exact fun f hf z => z.tilt gap ep cal key simple (sub.subset he) (sub.subset hf)
        (hub e he) (hub f hf)
  exact Nat.add_le_add (each _ (.inl rfl) sa) (each _ (.inr rfl) sb)

end
end Array101.Hol
#print axioms Array101.Hol.Far.tilt
#print axioms Array101.Hol.rectangles_mass

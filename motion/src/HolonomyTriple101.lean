import HolonomyRank101

/- Three references at once: a positive rescaling may depend on the entire
edge. Neither weights nor pencil thresholds need be fixed across the family. -/
namespace Array101.Hol.Three
open Lean.Grind Classical Aperture101 Local
noncomputable section
set_option maxHeartbeats 1400000
variable {V E K : Type} {r : Row V E} {t l G : List E} {k J n u : Nat}
  {e f : E} {slot : E → V} {rank : E → Nat}

theorem product_le (s : List Nat) (t : List E) (P Q R : E → Nat → Prop) (J N : Nat)
    (bound : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, J * count t (fun e => P e i ∧ Q e j ∧ R e k) ≤ N) :
    J * total t (fun e => count s (P e)*(count s (Q e)*count s (R e))) ≤ s.length^3*N := by
  have switch (e : E) :
      count s (P e)*(count s (Q e)*count s (R e)) =
      total s (fun i => count s (fun j => P e i ∧ Q e j) * count s (R e)) := by
    rw [count_total s (P e), Nat.mul_comm,← total_const]
    apply congrArg (total s)
    funext i
    by_cases a : P e i
    · simp [a,yes]
    · simp [a,yes,count_total,total_flat]
  simp only [switch]
  rw [total_flip t s (fun e i => count s (fun j => P e i ∧ Q e j) * count s (R e)),
    ← total_const,show s.length^3*N = s.length*(s.length^2*N) by
      rw [← Nat.mul_assoc, Nat.mul_comm s.length (s.length^2)];rfl]
  apply total_le
  intro i hi
  refine mass_le _ _ _ _ _ _ ?_
  intro j hj k hk
  simpa only [and_assoc] using bound i hi j hj k hk

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x : V → K} {v d : E → K} {η : K}

def neighbor (v : E → K) (η : K)
    (slot : E → V) (rank : E → Nat) (k : Nat) (e f : E) :=
  slot f = slot e ∧ Within rank k e f ∧
    Close η (v e) (v f)

def ref (t : List E) (v : E → K) (η : K)
    (slot : E → V) (rank : E → Nat) (k : Nat) (e : E) (u : Nat) :=
  ∃ f ∈ t, neighbor v η slot rank k e f ∧ rank f % (4*k) = u

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem injective (kp : 0 < k) (c : Clear t slot rank) (nd : t.Nodup) (e : E) :
    count t (neighbor v η slot rank k e) ≤
      count (List.range (4*k)) (ref t v η slot rank k e) := by
  let T := select t (neighbor v η slot rank k e)
  have inj : (T.map (fun f => rank f % (4*k))).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show T.Nodup from nd.filter _)
    intro f g hf hg ne eq
    obtain ⟨mf,sf,⟨d,e'⟩,_⟩ := select_in hf
    obtain ⟨mg,sg,⟨j,k'⟩,_⟩ := select_in hg
    exact ne (c f mf g mg (sf.trans sg.symm) (congruent (by omega) (by omega) eq))
  have sub : T.map (fun f => rank f % (4*k)) ⊆
      select (List.range (4*k)) (ref t v η slot rank k e) := by
    intro i hi
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,h⟩ := select_in m
    exact select_yes (List.mem_range.mpr (Nat.mod_lt _ (by omega))) ⟨f,l,h,rfl⟩
  have b := inj.length_le_of_subset sub
  rw [List.length_map] at b
  exact b

theorem reference {u : Nat} (wp : ∀ i ∈ t, 0 < v i)
    (kp : 0 < k) (c : Clear t slot rank) (ep : 0 ≤ η) (small : η ≤ 1)
    (hf : f ∈ t)
    (eq : slot e = slot f) (dist : Within rank k e f)
    (h₁ : ref t v η slot rank k e u) (h₂ : ref t v η slot rank k f u) :
    v e ≤ (1+3*η)*v f := by
  obtain ⟨a,ha,⟨sa,⟨a₁,a₂⟩,qa⟩,ca⟩ := h₁
  obtain ⟨b,hb,⟨sb,⟨b₁,b₂⟩,qb⟩,cb⟩ := h₂
  have ⟨d₁,d₂⟩ := dist
  have ab := c _ ha _ hb ((sa.trans eq).trans sb.symm)
    (congruent (by omega) (by omega) (ca.trans cb.symm))
  rw [ab] at qa
  exact Close.via ep small (wp _ hf) qa qb



def Smooth (G : List E) (v : E → K) (η : K) (slot : E → V) :=
  ∀ e ∈ G, ∀ f ∈ G, slot e = slot f → v e ≤ (1+η)*v f

def Chosen (G : List E) (v : E → K) (η : K) (slot : E → V) (rank : E → Nat) (k : Nat) :=
  ∀ e ∈ G, ∀ f ∈ G, slot e = slot f → Within rank k e f → v e ≤ (1+η)*v f

def ballots (r : Row V E) (t : List E) (p q z : E → K) (η : K) (a b c : E → Nat) (k : Nat) :=
  total t (fun e => count t (neighbor p η r.A a k e) *
    (count t (neighbor q η r.B b k e) * count t (neighbor z η r.C c k e)))

theorem limit {a b c : E → Nat} {p q z : E → K}
    (pp : ∀ e ∈ t, 0 < p e) (qp : ∀ e ∈ t, 0 < q e) (zp : ∀ e ∈ t, 0 < z e)
    (nd : t.Nodup) (kp : 0 < k) (ca : Clear t r.A a) (cb : Clear t r.B b)
    (cc : Clear t r.C c) (ep : 0 ≤ η) (small : η ≤ 1)
    (esc : ∀ l, l.Sublist t → n^2 ≤ J*l.length →
      Chosen l p (3*η) r.A a k → Chosen l q (3*η) r.B b k → Chosen l z (3*η) r.C c k → False) :
    J * ballots r t p q z η a b c k ≤ (4*k)^3 * n^2 := by
  let P := ref t p η r.A a k
  let Q := ref t q η r.B b k
  let R := ref t z η r.C c k
  have bound : J * total t (fun e => count (List.range (4*k)) (P e) *
      (count (List.range (4*k)) (Q e)*count (List.range (4*k)) (R e))) ≤
      (List.range (4*k)).length^3*n^2 := by
    apply product_le
    intro i _ j _ m _
    let T := select t (fun e => P e i ∧ Q e j ∧ R e m)
    apply Nat.le_of_lt
    apply Nat.lt_of_not_ge
    intro den
    apply esc T List.filter_sublist den
    · intro e he f hf eq near
      obtain ⟨_,l,_⟩ := select_in he
      obtain ⟨h,u,_⟩ := select_in hf
      exact reference pp kp ca ep small h eq near l u
    · intro e he f hf eq near
      obtain ⟨_,_,l,_⟩ := select_in he
      obtain ⟨h,_,u,_⟩ := select_in hf
      exact reference qp kp cb ep small h eq near l u
    · intro e he f hf eq near
      obtain ⟨_,_,_,l⟩ := select_in he
      obtain ⟨h,_,_,u⟩ := select_in hf
      exact reference zp kp cc ep small h eq near l u
  rw [List.length_range] at bound
  refine Nat.le_trans (Nat.mul_le_mul_left J (total_mono t ?_)) bound
  intro e _
  exact Nat.mul_le_mul (injective kp ca nd e)
    (Nat.mul_le_mul (injective kp cb nd e) (injective kp cc nd e))

def pa (r : Row V E) (x : V → K) (d : E → K) (e : E) :=
  d e*(x (r.C e)-x (r.B e))
def pb (r : Row V E) (x : V → K) (d : E → K) (e : E) :=
  d e*(x (r.C e)-x (r.A e))
def pc (r : Row V E) (x : V → K) (d : E → K) (e : E) :=
  d e*(x (r.B e)-x (r.A e))

theorem good (g : Gap r G x) (dp : ∀ e ∈ G, 0 < d e) (e : E) (h : e ∈ G) :
    0 < pa r x d e ∧ 0 < pb r x d e ∧ 0 < pc r x d e := by
  have := g e h e h
  exact ⟨OrderedRing.mul_pos (dp e h) (by grind),OrderedRing.mul_pos (dp e h) (by grind),
    OrderedRing.mul_pos (dp e h) (by grind)⟩

theorem choose_slot (pos : ∀ e ∈ G, 0 < v e) (h : Smooth G v η slot) :
    ∃ y : V → K, (∀ i, 0 < y i) ∧ ∀ e ∈ G, Close η (y (slot e)) (v e) := by
  let pen := fun i => ∃ e ∈ G, slot e = i
  let y := fun i => if m : pen i then v m.choose else 1
  refine ⟨y,?_,?_⟩
  · intro i
    unfold y
    split
    · rename_i m; exact pos _ m.choose_spec.1
    · grind
  intro e he
  have m : pen (slot e) := ⟨e,he,rfl⟩
  rw [show y (slot e) = v m.choose from dif_pos m]
  exact ⟨h _ m.choose_spec.1 _ he m.choose_spec.2,
    h _ he _ m.choose_spec.1 m.choose_spec.2.symm⟩

theorem same_price {b c u v t : K}
    (ep : 0 ≤ η) (small : η ≤ 1) (ap : 0 < v) (bp : 0 < b) (cp : 0 < c)
    (dp : 0 < u) (p : Close η b (u*t)) (q : Close η c (u*v)) :
    Close (3*η) (b*v) (c*t) := by
  have tp : 0 < t := by
    by_cases l : t ≤ 0
    · have neg := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt dp)
      have := OrderedRing.mul_le_mul_of_nonneg_left (show u*t ≤ 0 by grind) (show (0:K) ≤ 1+η by grind)
      have := p.1
      grind
    · grind
  have l : Close η (b*v) (u*t*v) := by
    have m := OrderedRing.mul_le_mul_of_nonneg_right p.1 (Std.le_of_lt ap)
    have n := OrderedRing.mul_le_mul_of_nonneg_right p.2 (Std.le_of_lt ap)
    unfold Close
    grind
  have r' : Close η (c*t) (u*t*v) := by
    have m := OrderedRing.mul_le_mul_of_nonneg_right q.1 (Std.le_of_lt tp)
    have n := OrderedRing.mul_le_mul_of_nonneg_right q.2 (Std.le_of_lt tp)
    unfold Close
    grind
  exact ⟨Close.via ep small (OrderedRing.mul_pos cp tp) l r',
    Close.via ep small (OrderedRing.mul_pos bp ap) r' l⟩

theorem joint (g : Gap r G x) (dp : ∀ e ∈ G, 0 < d e)
    (ep : 0 ≤ η) (small : η ≤ 1)
    (a : Smooth G (pa r x d) η r.A)
    (b : Smooth G (pb r x d) η r.B)
    (c : Smooth G (pc r x d) η r.C) :
    ∃ w, Fit r G x w (3*η) := by
  obtain ⟨A,ap,aa⟩ := choose_slot (fun _ e => (good g dp _ e).1) a
  obtain ⟨B,bp,bb⟩ := choose_slot (fun _ e => (good g dp _ e).2.1) b
  obtain ⟨C,cp,cc⟩ := choose_slot (fun _ e => (good g dp _ e).2.2) c
  let openA := fun i => ∃ e ∈ G, r.A e = i
  let openB := fun i => ∃ e ∈ G, r.B e = i
  let w := fun i => if openA i then A i else if openB i then B i else C i
  have wp (i) : 0 < w i := by
    unfold w
    split
    · exact ap _
    · split
      · exact bp _
      · exact cp _
  have ha (e) (he : e ∈ G) : w (r.A e) = A (r.A e) := if_pos ⟨_,he,rfl⟩
  have hb (e) (he : e ∈ G) : w (r.B e) = B (r.B e) := by
    have miss : ¬openA (r.B e) := by
      rintro ⟨f,hf,q⟩
      have := (g f hf e he).1
      grind
    unfold w
    rw [if_neg miss,if_pos (show openB (r.B e) from ⟨_,he,rfl⟩)]
  have hc (e) (he : e ∈ G) : w (r.C e) = C (r.C e) := by
    have m : ¬openA (r.C e) := by
      rintro ⟨f,hf,q⟩
      have := g f hf e he
      have := g e he e he
      grind
    have n : ¬openB (r.C e) := by
      rintro ⟨f,hf,q⟩
      have := g f hf e he
      grind
    unfold w
    rw [if_neg m,if_neg n]
  refine ⟨w,wp,?_⟩
  intro i j P Q edge
  cases edge <;> rename_i e he <;>
    have dist : 0 < x (r.B e) - x (r.A e) := by have := g e he e he; grind
  all_goals
    have l := same_price ep small dist (ap _) (cp _) (dp _ he) (aa _ he) (cc _ he)
    have z := same_price ep small dist (bp _) (cp _) (dp _ he) (bb _ he) (cc _ he)
    simp only [hc _ he,ha _ he,hb _ he]
    first | exact l.1 | exact l.2 | exact z.1 | exact z.2

end
end Array101.Hol.Three
#print axioms Array101.Hol.Three.limit
#print axioms Array101.Hol.Three.joint

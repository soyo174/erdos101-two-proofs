import HolonomyPack101
/- Anchor opposite a leg means B on a CA leg, A on a CB leg.
A multiplicative defect controls transverse displacement from every line,
using only the displacements of the opposite anchors. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 900000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}
  {a b c i : V} {P Q : V × V} {u v : List V} {p q p' q' : List (V × V)}
  [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x y h : V → K} {L δ : K}

def apex (r : Row V E) (t : List E) (a : V) (P Q : V × V) : V :=
  if ∃ e ∈ t, r.C e = a then P.2 else Q.2

def anchors (r : Row V E) (t : List E) :
    List V → List (V × V) → List (V × V) → List V
  | a::v, P::p, Q::q => apex r t a P Q :: anchors r t v p q
  | _, _, _ => []

def signed (r : Row V E) (t : List E) (h : V → K) (a : V) :=
  if ∃ e ∈ t, r.A e = a then -(h a) else h a

def Align (r : Row V E) (t : List E) (x h : V → K) :=
  ∀ e ∈ t, Cross x h (r.A e) (r.B e) (r.C e)

def Bound (r : Row V E) (t : List E) (x : V → K) (L : K) :=
  ∀ e ∈ t, x (r.C e) - x (r.A e) ≤ L

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem remainder (fl : Flat r t x y) (U W J : K) :
    Align r t x (fun i => U*x i + W*y i + J) := by
  intro e he
  have := (fl e he).1
  unfold Cross at *
  grind

theorem anchors_at (g : Gap r t x) {e : E} (he : e ∈ t) :
    (∃ f ∈ t, r.C f = r.C e) ∧
    ¬(∃ f ∈ t, r.C f = r.A e) ∧ ¬(∃ f ∈ t, r.C f = r.B e) ∧
    (∃ f ∈ t, r.A f = r.A e) ∧
    ¬(∃ f ∈ t, r.A f = r.B e) ∧ ¬(∃ f ∈ t, r.A f = r.C e) := by
  refine ⟨⟨e,he,rfl⟩,?_,?_,⟨e,he,rfl⟩,?_,?_⟩ <;>
    rintro ⟨f,hf,h⟩ <;>
    have := g f hf e he <;> have := g e he f hf <;> have := g e he e he <;> grind

theorem Leg.error (l : Leg r t a b P Q) (g : Gap r t x) (bin : Bound r t x L)
    (fl : Align r t x h) (touch : Box δ (h (apex r t a P Q))) :
    Box (δ*L) (signed r t h a * (x Q.1 - x Q.2) - signed r t h b * (x P.1 - x P.2)) := by
  cases l <;> rename_i e he <;>
    obtain ⟨cc,ca,cb,aa,ab,ac⟩ := anchors_at g he <;>
    have k := g e he e he <;> have m := bin e he <;>
    have al := fl e he <;> unfold Cross at al <;>
    simp only [apex,signed,if_pos cc,if_neg ca,if_neg cb,if_pos aa,if_neg ab,if_neg ac] at touch ⊢
  · have b := touch.prod (show Box L (x (r.C e)-x (r.A e)) by unfold Box; grind)
    unfold Box at *; grind
  · have b := touch.prod (show Box L (x (r.C e)-x (r.B e)) by unfold Box; grind)
    unfold Box at *; grind
  · have b := touch.prod (show Box L (x (r.C e)-x (r.A e)) by unfold Box; grind)
    unfold Box at *; grind
  · have b := touch.prod (show Box L (x (r.C e)-x (r.B e)) by unfold Box; grind)
    unfold Box at *; grind

theorem Leg.both (l : Leg r t a b P Q) (g : Gap r t x) (bin : Bound r t x L) :
    Box L (x P.1-x P.2) ∧ Box L (x Q.1-x Q.2) := by
  cases l <;> rename_i e he <;> have k := g e he e he <;> have m := bin e he <;>
    dsimp [Box] <;> grind

theorem Trace.size (tr : Trace r t a b u p q) (g : Gap r t x) (bin : Bound r t x L) :
    Box (L^u.length) (eval x q) := by
  induction tr with
  | nil =>
    rw [List.length_nil,Semiring.pow_zero,eval]
    unfold Box; grind
  | @cons a b c P Q v p q l _ ih =>
    have m := ih.prod (l.both g bin).2
    cases Q
    rw [List.length_cons,Semiring.pow_succ,eval]
    dsimp only at m
    unfold Box at *
    grind

theorem Trace.telescope (tr : Trace r t a b u p q) (g : Gap r t x) (bin : Bound r t x L)
    (fl : Align r t x h) (touch : ∀ i ∈ anchors r t u p q, Box δ (h i)) :
    Box ((u.length:K)*L^u.length*δ) (signed r t h a * eval x q - signed r t h b * eval x p) := by
  induction tr with
  | nil =>
    rw [List.length_nil,Semiring.natCast_zero,eval]
    unfold Box; grind
  | @cons a b c P Q v p q l w ih =>
    have rest := ih (fun i hi => touch i (List.mem_cons.mpr (.inr hi)))
    have v1 := (l.error g bin fl (touch _ (List.mem_cons.mpr (.inl rfl)))).prod (w.size g bin)
    have v2 := rest.prod (l.both g bin).1
    cases P; cases Q
    rw [List.length_cons,Semiring.pow_succ,Semiring.natCast_succ,eval,eval]
    dsimp only at v1 v2
    unfold Box at *
    grind

theorem Trace.join_anchors (tr : Trace r t a b u p q) (v : List V) (p' q' : List (V × V)) :
    anchors r t (u++v) (p++p') (q++q') = anchors r t u p q ++ anchors r t v p' q' := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,anchors,ih]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Trace.turn (tr : Trace r t a b u p q) (back : Trace r t b a v p' q')
    (mem : i ∈ u) (x : V → K) :
    ∃ w P Q, Trace r t i i w P Q ∧ w.length = u.length + v.length ∧
      eval x P = eval x p * eval x p' ∧ eval x Q = eval x q * eval x q' ∧
      anchors r t w P Q ⊆ anchors r t u p q ++ anchors r t v p' q' := by
  induction tr generalizing v p' q' with
  | nil => simp at mem
  | @cons a b c A B d j k l z ih =>
    rcases List.mem_cons.mp mem with rfl|here
    · have w := Trace.cons l z
      refine ⟨_,_,_,w.join back,List.length_append,eval_join _ _ _,eval_join _ _ _,?_⟩
      rw [w.join_anchors]
      exact fun _ h => h
    · have tail := back.join (Trace.cons l (.nil b))
      obtain ⟨w,P,Q,m,len,Px,Qx,T⟩ := ih tail here
      refine ⟨w,P,Q,m,?_,?_,?_,?_⟩
      · rw [List.length_append] at len
        simp only [List.length_nil,List.length_cons] at len ⊢
        omega
      · cases A
        rw [Px,eval_join]
        simp only [eval]
        grind
      · cases B
        rw [Qx,eval_join]
        simp only [eval]
        grind
      · rw [back.join_anchors] at T
        intro h hh
        have hh' := T hh
        simp only [anchors,List.mem_append,List.mem_cons,List.not_mem_nil] at hh' ⊢
        grind

theorem Trace.control (tr : Trace r t a a u p q) (g : Gap r t x) (bin : Bound r t x L)
    (fl : Align r t x h) (touch : ∀ j ∈ anchors r t u p q, Box δ (h j)) (mem : i ∈ u) :
    Box ((u.length:K)*L^u.length*δ) ((eval x p - eval x q)*h i) := by
  obtain ⟨w,P,Q,z,len,a,b,m⟩ := tr.turn (.nil a) mem x
  simp only [anchors,List.append_nil] at m
  rw [List.length_nil,Nat.add_zero] at len
  have result := z.telescope g bin fl (fun j h => touch j (m h))
  rw [len,a,b,eval] at result
  unfold signed Box at result
  unfold Box
  split at result <;> grind


def Vanish (r : Row V E) (h : V → K) (e : E) :=
  h (r.A e) = 0 ∧ h (r.B e) = 0 ∧ h (r.C e) = 0

theorem Leg.vanish (l : Leg r t a b P Q) (g : Gap r t x)
    (hit : h a = 0) (hit' : h b = 0) (zero : h (apex r t a P Q) = 0) :
    ∃ e ∈ t, Vanish r h e ∧ Leg r [e] a b P Q := by
  cases l <;> rename_i e he <;>
    obtain ⟨cc,ca,cb,_,_,_⟩ := anchors_at g he <;>
    simp only [apex,if_pos cc,if_neg ca,if_neg cb] at zero <;>
    refine ⟨e,he,by unfold Vanish; grind,?_⟩
  · exact .ca e (by simp)
  · exact .cb e (by simp)
  · exact .ac e (by simp)
  · exact .bc e (by simp)

theorem singleton (g : Gap r t x) {e : E} (m : e ∈ t) :
    ∃ w : V → K, Scale r [e] x w := by
  obtain ⟨h1,h2,_⟩ := g e m e m
  let w := fun i =>
    if i = r.A e then x (r.C e) - x (r.B e)
    else if i = r.B e then x (r.C e) - x (r.A e)
    else x (r.B e) - x (r.A e)
  refine ⟨w,?_,?_⟩
  · intro i; unfold w; split
    · grind
    · split <;> grind
  · have na : r.B e ≠ r.A e := by grind
    have nc : r.C e ≠ r.A e := by grind
    have nb : r.C e ≠ r.B e := by grind
    intro a b P Q l
    cases l <;> rename_i u hu <;> obtain rfl := List.mem_singleton.mp hu <;>
      simp only [w,if_pos rfl,if_neg na,if_neg nc,if_neg nb] <;> grind

theorem Trace.single (tr : Trace r t a b u p q) (g : Gap r t x) {e : E}
    (same : ∀ f ∈ t, Vanish r h f → f = e)
    (zero : ∀ i ∈ anchors r t u p q, h i = 0) (roots : ∀ i ∈ u, h i = 0)
    (final : h b = 0) : Trace r [e] a b u p q := by
  induction tr with
  | nil => exact .nil _
  | @cons a b c A B v p q l w ih =>
    have hz := roots _ (List.mem_cons.mpr (.inl rfl))
    have key : h b = 0 := by
      cases w with
      | nil => exact final
      | cons _ _ => exact roots _ (by simp)
    obtain ⟨f,hf,z,l'⟩ := l.vanish g hz key (zero _ (List.mem_cons.mpr (.inl rfl)))
    rw [same f hf z] at l'
    exact .cons l' (ih (fun _ j => zero _ (List.mem_cons.mpr (.inr j)))
      (fun _ j => roots _ (List.mem_cons.mpr (.inr j))) final)

theorem Trace.outside (tr : Trace r t a a u p q) (g : Gap r t x) (bin : Bound r t x L)
    (fl : Align r t x h) (ne : eval x p ≠ eval x q)
    (one : ∀ e ∈ t, Vanish r h e → ∀ f ∈ t, Vanish r h f → f = e) :
    ∃ i ∈ anchors r t u p q, h i ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have zero (i : V) (m : i ∈ anchors r t u p q) : h i = 0 :=
    Classical.byContradiction (fun b => no ⟨i,m,b⟩)
  have roots (i : V) (m : i ∈ u) : h i = 0 := by
    have z := tr.control (δ:=0) g bin fl
      (fun j hj => by rw [zero j hj]; unfold Box; grind) m
    have nz : eval x p - eval x q ≠ 0 := by grind
    unfold Box at z
    have zk : (eval x p - eval x q) * h i = 0 := by grind
    grind
  have find : ∃ e ∈ t, Vanish r h e ∧ h a = 0 := by
    cases tr with
    | nil => exact (ne rfl).elim
    | @cons _ b _ A B v p q l w =>
      have hit := roots _ (List.mem_cons.mpr (.inl rfl))
      have key : h b = 0 := by
        cases w with
        | nil => exact hit
        | cons _ _ => exact roots _ (by simp)
      obtain ⟨e,he,z,_⟩ := l.vanish g hit key (zero _ (List.mem_cons.mpr (.inl rfl)))
      exact ⟨e,he,z,hit⟩
  obtain ⟨e,m,hit,ha⟩ := find
  obtain ⟨w,ws⟩ := singleton g m
  have id := ws.chain (tr.single g (one e m hit) zero roots ha)
  have nz : w a ≠ 0 := by have := ws.1 a; grind
  have ze : w a * (eval x p - eval x q) = 0 := by grind
  grind

theorem single_line {Z : E → K × K}
    (showing : ∀ e ∈ t, On x y (Z e) (r.A e) ∧ On x y (Z e) (r.B e))
    (unq : ∀ e ∈ t, ∀ f ∈ t, Z e = Z f → e = f)
    (g : Gap r t x) {U W J : K} (proper : U ≠ 0 ∨ W ≠ 0) :
    ∀ e ∈ t, Vanish r (fun i => U*x i + W*y i + J) e →
      ∀ f ∈ t, Vanish r (fun i => U*x i + W*y i + J) f → f = e := by
  have sides (e : E) (he : e ∈ t) (z : Vanish r (fun i => U*x i + W*y i + J) e) :
      U + W*(Z e).1 = 0 ∧ J + W*(Z e).2 = 0 := by
    obtain ⟨a,b⟩ := showing e he
    obtain ⟨a0,b0,_⟩ := z
    unfold On at a b
    dsimp only at a0 b0
    rw [a] at a0
    rw [b] at b0
    have nonzero : x (r.B e)-x (r.A e) ≠ 0 := by have := (g e he e he).1; grind
    have prod : (U+W*(Z e).1)*(x (r.B e)-x (r.A e)) = 0 := by grind
    have eq : U + W*(Z e).1 = 0 := by grind
    grind
  intro e he z f hf t
  obtain ⟨a,b⟩ := sides e he z
  obtain ⟨a',b'⟩ := sides f hf t
  have nz : W ≠ 0 := by grind
  have p : W*((Z f).1 - (Z e).1) = 0 := by grind
  have q : W*((Z f).2 - (Z e).2) = 0 := by grind
  exact unq f hf e he (Prod.ext (by grind) (by grind))

theorem Trace.span {Z : E → K × K} (tr : Trace r t a a u p q)
    (g : Gap r t x) (bin : Bound r t x L) (fl : Flat r t x y)
    (showing : ∀ e ∈ t, On x y (Z e) (r.A e) ∧ On x y (Z e) (r.B e))
    (unq : ∀ e ∈ t, ∀ f ∈ t, Z e = Z f → e = f) (ne : eval x p ≠ eval x q)
    {U W : K} (J : K) (proper : U ≠ 0 ∨ W ≠ 0) :
    ∃ i ∈ anchors r t u p q, U*x i + W*y i + J ≠ 0 :=
  tr.outside g bin (remainder fl U W J) ne (single_line showing unq g proper)

end
end Array101.Hol
#print axioms Array101.Hol.Trace.control
#print axioms Array101.Hol.Trace.outside

#print axioms Array101.Hol.Trace.span

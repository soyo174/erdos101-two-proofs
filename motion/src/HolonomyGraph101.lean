import ApertureStamp101
/- Holonomy for a finite marked family. Multiplicative consistency on walks
   of length ≤2|S|+1 suffices. No global continuity of ratios is assumed. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
set_option maxHeartbeats 900000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}
  {a b c : V} {P Q : V × V} {u v : List V} {p q p' q' : List (V × V)}

inductive Leg (r : Row V E) (t : List E) : V → V → V × V → V × V → Prop where
  | ca (e : E) (h : e ∈ t) :
      Leg r t (r.C e) (r.A e) (r.C e, r.B e) (r.B e, r.A e)
  | cb (e : E) (h : e ∈ t) :
      Leg r t (r.C e) (r.B e) (r.C e, r.A e) (r.B e, r.A e)
  | ac (e : E) (h : e ∈ t) :
      Leg r t (r.A e) (r.C e) (r.B e, r.A e) (r.C e, r.B e)
  | bc (e : E) (h : e ∈ t) :
      Leg r t (r.B e) (r.C e) (r.B e, r.A e) (r.C e, r.A e)

theorem Leg.rev (h : Leg r t a b P Q) : Leg r t b a Q P := by
  cases h with
  | ca e h => exact .ac e h
  | cb e h => exact .bc e h
  | ac e h => exact .ca e h
  | bc e h => exact .cb e h

theorem Leg.inside (h : Leg r t a b P Q) (g : Ground r s t) :
    a ∈ s ∧ b ∈ s ∧ P.1 ∈ s ∧ P.2 ∈ s ∧ Q.1 ∈ s ∧ Q.2 ∈ s := by
  cases h <;> rename_i e he <;> obtain ⟨h1,h2,h3,_⟩ := g e he <;> simp [h1,h2,h3]

inductive Trace (r : Row V E) (t : List E) :
    V → V → List V → List (V × V) → List (V × V) → Prop where
  | nil (a : V) : Trace r t a a [] [] []
  | cons {a b c : V} {P Q : V × V} {v : List V} {p q : List (V × V)}
      (h : Leg r t a b P Q) (w : Trace r t b c v p q) :
      Trace r t a c (a :: v) (P :: p) (Q :: q)

theorem Trace.ground (h : Trace r t a b u p q) (g : Ground r s t) :
    u ⊆ s := by
  induction h with
  | nil => simp
  | cons k _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hh
    · exact (k.inside g).1
    · exact ih hh

theorem Trace.join (h : Trace r t a b u p q) (k : Trace r t b c v p' q') :
    Trace r t a c (u++v) (p++p') (q++q') := by
  induction h with
  | nil => exact k
  | cons r _ ih => exact .cons r (ih k)

theorem Trace.rev (h : Trace r t a b u p q) :
    ∃ v, v.length = u.length ∧ Trace r t b a v q.reverse p.reverse := by
  induction h with
  | nil => exact ⟨[],rfl,.nil _⟩
  | @cons a b c P Q v p q l _ ih =>
    obtain ⟨w,hw,k⟩ := ih
    exact ⟨w++[b],by simp [hw],by
      rw [List.reverse_cons,List.reverse_cons]
      exact k.join (.cons l.rev (.nil _))⟩

theorem Trace.from_mem (h : Trace r t a b u p q) (hi : c ∈ u) :
    ∃ v p' q', v.Sublist u ∧ Trace r t c b v p' q' := by
  induction h with
  | nil => simp at hi
  | cons l k ih =>
    rcases List.mem_cons.mp hi with rfl|m
    · exact ⟨_,_,_,List.Sublist.refl _,.cons l k⟩
    · obtain ⟨v,P,Q,w,d⟩ := ih m
      exact ⟨v,P,Q,w.cons _,d⟩

theorem Trace.shorten (h : Trace r t a b u p q) :
    ∃ v p' q', v.Nodup ∧ Trace r t a b v p' q' := by
  induction h with
  | nil => exact ⟨[],[],[],by simp,.nil _⟩
  | @cons a b c P Q v p q l _ ih =>
    obtain ⟨w,i,j,nd,tr⟩ := ih
    by_cases mem : a ∈ w
    · obtain ⟨z,p',q',s,r⟩ := tr.from_mem mem
      exact ⟨z,p',q',nd.sublist s,r⟩
    · exact ⟨_,_,_,List.nodup_cons.mpr ⟨mem,nd⟩,.cons l tr⟩

def Reach (r : Row V E) (t : List E) (a b : V) := ∃ v p q, Trace r t a b v p q

theorem Reach.short (h : Reach r t a b) (g : Ground r s t) :
    ∃ v p q, v.length ≤ s.length ∧ Trace r t a b v p q := by
  obtain ⟨_,_,_,tr⟩ := h
  obtain ⟨v,p,q,nd,r⟩ := tr.shorten
  exact ⟨v,p,q,nd.length_le_of_subset (r.ground g),r⟩

noncomputable def root (r : Row V E) (t : List E) (a : V) :=
  Classical.choose (show ∃ i, Reach r t i a from ⟨a,[],[],[],.nil a⟩)

theorem root_spec (r : Row V E) (t : List E) (a : V) : Reach r t (root r t a) a :=
  Classical.choose_spec (show ∃ i, Reach r t i a from ⟨a,[],[],[],.nil a⟩)

theorem Leg.root_eq (h : Leg r t a b P Q) : root r t a = root r t b := by
  have e : (fun i => Reach r t i a) = fun i => Reach r t i b := by
    funext i
    apply propext
    constructor
    · rintro ⟨u,p,q,tr⟩
      exact ⟨_,_,_,tr.join (.cons h (.nil _))⟩
    · rintro ⟨u,p,q,tr⟩
      exact ⟨_,_,_,tr.join (.cons h.rev (.nil _))⟩
  unfold root
  exact (show ∀ P Q : V → Prop, ∀ x : ∃ i, P i, ∀ y : ∃ i, Q i,
    P = Q → Classical.choose x = Classical.choose y from by
      intro P Q x y eq
      subst Q
      rfl) _ _ _ _ e

theorem Leg.source (h : Leg r t a b P Q) :
    ∃ e ∈ t, ∀ l : List E, e ∈ l → Leg r l a b P Q := by
  cases h with
  | ca e h => exact ⟨e,h,fun _ => .ca e⟩
  | cb e h => exact ⟨e,h,fun _ => .cb e⟩
  | ac e h => exact ⟨e,h,fun _ => .ac e⟩
  | bc e h => exact ⟨e,h,fun _ => .bc e⟩

theorem Trace.support (h : Trace r t a b u p q) :
    ∃ k : List E, k ⊆ t ∧ k.length = u.length ∧
      ∀ l : List E, k ⊆ l → Trace r l a b u p q := by
  induction h with
  | nil => exact ⟨[],by simp,rfl,fun _ _ => .nil _⟩
  | cons leg _ ih =>
    obtain ⟨e,he,one⟩ := leg.source
    obtain ⟨k,sub,len,ok⟩ := ih
    refine ⟨e::k,?_,by simp [len],?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl|q
      · exact he
      · exact sub q
    · intro l m
      exact .cons (one l (m (by simp))) (ok l fun _ h => m (List.mem_cons.mpr (.inr h)))

theorem Trace.mono {l : List E} (h : Trace r t a b u p q) (ht : t ⊆ l) :
    Trace r l a b u p q := by
  obtain ⟨_,sub,_,run⟩ := h.support
  exact run _ (fun _ m => ht (sub m))

def op (f : V → V) (z : V × V) := (f z.1, f z.2)

def Morph (r : Row V E) (t t' : List E) (f : V → V) :=
  ∀ e ∈ t, ∃ j ∈ t', f (r.A e) = r.A j ∧ f (r.B e) = r.B j ∧
         f (r.C e) = r.C j ∧ f (r.D e) = r.D j

theorem Leg.relabel {t' : List E} {f : V → V} (h : Leg r t a b P Q) (m : Morph r t t' f) :
    Leg r t' (f a) (f b) (op f P) (op f Q) := by
  cases h <;> rename_i e he <;> obtain ⟨j,hj,x,y,z,_⟩ := m e he <;>
    simp only [op,x,y,z]
  · exact .ca _ hj
  · exact .cb _ hj
  · exact .ac _ hj
  · exact .bc _ hj

theorem Trace.relabel {t' : List E} {f : V → V} (h : Trace r t a b u p q)
    (m : Morph r t t' f) :
    Trace r t' (f a) (f b) (u.map f) (p.map (op f)) (q.map (op f)) := by
  induction h with
  | nil => exact .nil _
  | cons l _ ih => exact .cons (l.relabel m) ih

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {x : V → K} {z δ : K} {n : Nat}

def eval (x : V → K) : List (V × V) → K
  | [] => 1
  | (i,j)::q => (x i - x j)*eval x q

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eval_join (x : V → K) (p q : List (V × V)) :
    eval x (p++q) = eval x p * eval x q := by
  induction p with
  | nil => simp only [List.nil_append,eval]; grind
  | cons z _ ih => cases z; simp only [List.cons_append,eval,ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eval_rev (x : V → K) (p : List (V × V)) : eval x p.reverse = eval x p := by
  induction p with
  | nil => rfl
  | cons z _ ih => cases z; simp only [List.reverse_cons,eval_join,ih,eval]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eval_map (f : V → V) (p : List (V × V)) :
    eval x (p.map (op f)) = eval (fun i => x (f i)) p := by
  induction p with
  | nil => rfl
  | cons z _ ih => cases z; simp only [List.map_cons,op,eval,ih]

theorem Leg.pos (h : Leg r t a b P Q) (g : Gap r t x) :
    0 < x P.1 - x P.2 ∧ 0 < x Q.1 - x Q.2 := by
  cases h <;> rename_i e he <;> obtain ⟨u,v,_⟩ := g e he e he <;> dsimp <;> grind

theorem Trace.pos (h : Trace r t a b u p q) (g : Gap r t x) :
    0 < eval x p ∧ 0 < eval x q := by
  induction h with
  | nil => exact ⟨OrderedRing.zero_lt_one,OrderedRing.zero_lt_one⟩
  | @cons a b c P Q v p q l _ ih =>
    cases P; cases Q
    exact ⟨OrderedRing.mul_pos (l.pos g).1 ih.1, OrderedRing.mul_pos (l.pos g).2 ih.2⟩

def Calm (r : Row V E) (t : List E) (x : V → K) (n : Nat) (δ : K) :=
  ∀ a v p q, Trace r t a a v p q → v.length ≤ 2*n+1 →
    Box δ (eval x p - eval x q)

def Scale (r : Row V E) (t : List E) (x w : V → K) :=
  (∀ i, 0 < w i) ∧ ∀ a b P Q, Leg r t a b P Q →
    w a * (x P.1 - x P.2) = w b * (x Q.1 - x Q.2)

theorem Calm.widen {ε : K} (h : Calm r t x n δ) (le : δ ≤ ε) : Calm r t x n ε :=
  fun _ _ _ _ tr len => (h _ _ _ _ tr len).widen le

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Calm.map {t' : List E} {f : V → V} (h : Calm r t' x n δ) (m : Morph r t t' f) :
    Calm r t (fun i => x (f i)) n δ := by
  intro a v p q tr len
  have z := h _ _ _ _ (tr.relabel m) (by simpa using len)
  rwa [eval_map,eval_map] at z

theorem pullThrough {a b u v x y A B : K} (p : 0 < x) (q : 0 < y)
    (s : a*x = A) (t : b*y = B) (h : Box 0 (A*(u*1*y)-x*(v*1*B))) :
    a*u = b*v := by
  have hh : A * (u*1*y) = x * (v*1*B) := by unfold Box at h; grind
  rw [← s,← t] at hh
  have nz : x*y ≠ 0 := by have := OrderedRing.mul_pos p q; grind
  have prod : (a*u - b*v)*(x*y) = 0 := by grind
  grind

theorem Calm.scale (h : Calm r t x n 0) (g : Ground r s t) (gap : Gap r t x)
    (cap : s.length ≤ n) : ∃ w, Scale r t x w := by
  have step (i : V) := (root_spec r t i).short g
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice step
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice hu
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice hp
  let w := fun i => eval x (p i) / eval x (q i)
  have bp (i : V) := (hq i).2.pos gap
  have de (i : V) : w i * eval x (q i) = eval x (p i) :=
    Field.div_mul_cancel (by have := (bp i).2; grind)
  refine ⟨w,?_,?_⟩
  · intro i
    have a := de i
    have b := bp i
    by_cases t : w i ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right t (Std.le_of_lt b.2)
      grind
    · grind
  · intro a b P Q edge
    obtain ⟨v,hv,back⟩ := (hq b).2.rev
    have path := (hq a).2.join ((Trace.cons edge (.nil _)).join back)
    have eq := edge.root_eq
    rw [eq] at path
    have len : (u a ++ ([a] ++ v)).length ≤ 2*n+1 := by
      rw [List.length_append,List.length_append,hv]
      have := (hq a).1
      have := (hq b).1
      simp only [List.length_cons,List.length_nil]
      omega
    have val := h _ _ _ _ path len
    cases P; cases Q
    simp only [eval_join,eval_rev,eval] at val
    have sa := de a
    have sb := de b
    have ca := (bp a).2
    have cb := (bp b).2
    exact pullThrough ca cb sa sb val

theorem Scale.chain {w : V → K} (sc : Scale r t x w) (tr : Trace r t a b u p q) :
    w a * eval x p = w b * eval x q := by
  induction tr with
  | nil => rfl
  | @cons a b c P Q v p q l _ ih =>
    obtain ⟨i,j⟩ := P
    obtain ⟨d,e⟩ := Q
    have eq := sc.2 _ _ _ _ l
    simp only [eval]
    dsimp only at eq
    grind

theorem Scale.calm {w : V → K} (sc : Scale r t x w) (n : Nat) : Calm r t x n 0 := by
  intro i v p q tr _
  have h := sc.chain tr
  have ne : w i ≠ 0 := by have := sc.1 i; grind
  have id : w i * (eval x p - eval x q) = 0 := by grind
  unfold Box; grind

end Array101.Hol
#print axioms Array101.Hol.Trace.support
#print axioms Array101.Hol.Scale.calm
#print axioms Array101.Hol.Trace.shorten
#print axioms Array101.Hol.Calm.scale

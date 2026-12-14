import Std
/- VERIFICATION ONLY. Verbatim private input Geometry101.lean, CapChart through CapSupply. Replace import of this file by Geometry101 in the Mathlib project; never import both. -/
/- CapChart101 -/
section
namespace CapChart101
open Lean.Grind
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
variable {V : Type}
variable {s : List V} {x y Y : V → R} {ε h : R} {i j a b c d : V}
variable {E : V → V → V → V → Prop}
inductive Role where
  | A | B | C | D
deriving DecidableEq
def Positioned (r : V → Role) (a b c d : V) : Prop :=
  r a = .A ∧ r b = .B ∧ r c = .C ∧ r d = .D
/-- The only part of no-five needed is the cap on nonvertical graphs.
The short witness lists need not be subsets of s. -/
def Cap (s : List V) (x y : V → R) : Prop :=
  ∀ m k : R, ∃ l : List V, l.length ≤ 4 ∧ ∀ v ∈ s, y v = m*x v+k → v ∈ l
end CapChart101
end

/- CapRoles101 -/
section
namespace CapRoles101
open Lean.Grind CapChart101
variable {V I : Type}
structure Quad (V : Type) where
  a : V
  b : V
  c : V
  d : V
def Quad.Distinct (q : Quad V) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d
def Quad.InList (q : Quad V) (s : List V) : Prop :=
  q.a ∈ s ∧ q.b ∈ s ∧ q.c ∈ s ∧ q.d ∈ s
def Quad.Aligned (q : Quad V) (r : V → Role) : Prop :=
  Positioned r q.a q.b q.c q.d
section Counting
variable [DecidableEq V]
private def slot (s : List V) (r : V → Role) (v : V) (i : Role) : Nat :=
  if v ∈ s then (if r v = i then 4 else 0) else 1
private def score (s : List V) (r : V → Role) (q : Quad V) : Nat :=
  slot s r q.a .A * slot s r q.b .B * slot s r q.c .C * slot s r q.d .D
private def paint (r : V → Role) (v : V) (i : Role) : V → Role :=
  fun u => if u = v then i else r u
private theorem slot_other (s : List V) (r : V → Role) {v u : V}
    (h : u ≠ v) (i j : Role) :
    slot (v::s) (paint r v i) u j = slot s r u j := by
  simp [slot,paint,h]
private theorem slot_here (s : List V) (r : V → Role) (v : V) (i j : Role) :
    slot (v::s) (paint r v i) v j = if i = j then 4 else 0 := by
  simp [slot,paint]
private theorem score_step (s : List V) (r : V → Role) (q : Quad V) (v : V)
    (hv : v ∉ s) (hd : q.Distinct) :
    score (v::s) (paint r v .A) q + score (v::s) (paint r v .B) q +
    score (v::s) (paint r v .C) q + score (v::s) (paint r v .D) q =
      4 * score s r q := by
  have hx (i : Role) : slot s r v i = 1 := by simp [slot,hv]
  unfold Quad.Distinct at hd
  by_cases ha : q.a = v
  · have hb : q.b ≠ v := by grind
    have hc : q.c ≠ v := by grind
    have he : q.d ≠ v := by grind
    simp [score,ha,slot_here,slot_other s r hb,slot_other s r hc,slot_other s r he,hx]
    grind
  by_cases hb : q.b = v
  · have hc : q.c ≠ v := by grind
    have he : q.d ≠ v := by grind
    simp [score,hb,slot_here,slot_other s r ha,slot_other s r hc,slot_other s r he,hx]
    grind
  by_cases hc : q.c = v
  · have he : q.d ≠ v := by grind
    simp [score,hc,slot_here,slot_other s r ha,slot_other s r hb,slot_other s r he,hx]
    grind
  by_cases he : q.d = v
  · simp [score,he,slot_here,slot_other s r ha,slot_other s r hb,slot_other s r hc,hx]
    grind
  simp only [score,slot_other s r ha,slot_other s r hb,slot_other s r hc,slot_other s r he]
  grind
private def total (s : List V) (r : V → Role) (es : List I) (q : I → Quad V) : Nat :=
  (es.map fun e => score s r (q e)).sum
private theorem total_step (s : List V) (r : V → Role) (es : List I) (q : I → Quad V)
    (v : V) (hv : v ∉ s) (hd : ∀ e ∈ es, (q e).Distinct) :
    total (v::s) (paint r v .A) es q + total (v::s) (paint r v .B) es q +
    total (v::s) (paint r v .C) es q + total (v::s) (paint r v .D) es q =
      4 * total s r es q := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    rw [List.forall_mem_cons] at hd
    have ht := ih hd.2
    have hs := score_step s r (q e) v hv hd.1
    simp only [total,List.map_cons,List.sum_cons] at ht ⊢
    omega
private theorem paint_all (s : List V) (es : List I) (q : I → Quad V)
    (hd : ∀ e ∈ es, (q e).Distinct) : ∃ r, es.length ≤ total s r es q := by
  induction s with
  | nil =>
    refine ⟨fun _ => .A,?_⟩
    simp [total,score,slot,List.map_const']
  | cons v s ih =>
    obtain ⟨r,hr⟩ := ih
    by_cases hv : v ∈ s
    · have hs (a : V) (i : Role) : slot (v::s) r a i = slot s r a i := by
        have hm : a ∈ v::s ↔ a ∈ s := by simp; grind
        simp [slot,hm]
      refine ⟨r,?_⟩
      simp only [total,score,hs] at hr ⊢
      exact hr
    have ht := total_step s r es q v hv hd
    apply Classical.byContradiction
    intro h
    have ha : ¬ es.length ≤ total (v::s) (paint r v .A) es q := fun hn => h ⟨_,hn⟩
    have hb : ¬ es.length ≤ total (v::s) (paint r v .B) es q := fun hn => h ⟨_,hn⟩
    have hc : ¬ es.length ≤ total (v::s) (paint r v .C) es q := fun hn => h ⟨_,hn⟩
    have he : ¬ es.length ≤ total (v::s) (paint r v .D) es q := fun hn => h ⟨_,hn⟩
    omega
private theorem score_full (s : List V) (r : V → Role) (q : Quad V)
    (h : q.InList s) :
    (q.Aligned r ∧ score s r q = 256) ∨ (¬ q.Aligned r ∧ score s r q = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp only [Quad.Aligned,Positioned,score,slot,ha,hb,hc,hd,if_true]
  split <;> split <;> split <;> split <;> grind
private theorem sublist_score (s : List V) (r : V → Role) (es : List I)
    (q : I → Quad V) (hin : ∀ e ∈ es, (q e).InList s) :
    ∃ l : List I, l.Sublist es ∧ (∀ e ∈ l, (q e).Aligned r) ∧
      total s r es q = 256*l.length := by
  induction es with
  | nil => exact ⟨[],.slnil,by simp,by simp [total]⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at hin
    obtain ⟨l,hl,ha,ht⟩ := ih hin.2
    rcases score_full s r _ hin.1 with ⟨he,hx⟩ | ⟨_,hx⟩
    · refine ⟨e::l,hl.cons_cons e,List.forall_mem_cons.mpr ⟨he,ha⟩,?_⟩
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
      omega
    · refine ⟨l,hl.cons e,ha,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at ht ⊢
      omega
end Counting
theorem coherent_roles (s : List V) (es : List I) (q : I → Quad V)
    (hin : ∀ e ∈ es, (q e).InList s) (hd : ∀ e ∈ es, (q e).Distinct) :
    ∃ (r : V → Role) (l : List I), l.Sublist es ∧ es.length ≤ 256*l.length ∧
      ∀ e ∈ l, (q e).Aligned r := by
  classical
  obtain ⟨r,hr⟩ := paint_all s es q hd
  obtain ⟨l,hl,ha,ht⟩ := sublist_score s r es q hin
  exact ⟨r,l,hl,by omega,ha⟩
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
def Quad.Uses (q : Quad V) (v : V) : Prop :=
  v=q.a ∨ v=q.b ∨ v=q.c ∨ v=q.d
def PairUnique (es : List I) (p : I → Quad V) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, ∀ v w, v ≠ w → (p e).Uses v → (p e).Uses w →
    (p f).Uses v → (p f).Uses w → e = f
end CapRoles101
end

/- CapPlane101 -/
section
namespace CapPlane101
open Lean.Grind CapChart101
variable {R V M : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
structure Equation (R : Type) [Lean.Grind.Field R] where
  A : R
  B : R
  K : R
  proper : A ≠ 0 ∨ B ≠ 0
def On (x y : V → R) (l : Equation R) (v : V) : Prop :=
  l.A*x v + l.B*y v = l.K
def NoFive (L : List V) (x y : V → R) : Prop :=
  ∀ U : List V, U.Sublist L → U.length = 5 → ∀ l : Equation R, ¬∀ v ∈ U, On x y l v
noncomputable def incidents (L : List V) (x y : V → R) (l : Equation R) : List V := by
  classical
  exact L.filter (fun v => decide (On x y l v))
variable {L : List V} {x y : V → R}
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem mem_incidents {l : Equation R} {v : V} :
    v ∈ incidents L x y l ↔ v ∈ L ∧ On x y l v := by
  classical
  simp [incidents]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem incidents_sublist (L : List V) (x y : V → R) (l : Equation R) :
    (incidents L x y l).Sublist L := by
  classical
  exact List.filter_sublist
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem NoFive.bound (h : NoFive L x y) (l : Equation R) :
    (incidents L x y l).length ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  let U := (incidents L x y l).take 5
  have hs : U.Sublist (incidents L x y l) := List.take_sublist _ _
  have hu : U.length = 5 := by unfold U; rw [List.length_take]; omega
  exact h U (hs.trans (incidents_sublist _ _ _ _)) hu l
    (fun _ hv => (mem_incidents.mp (hs.subset hv)).2)
def shear (x y : V → R) (t : R) (v : V) : R := x v + t*y v
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem NoFive.shear_cap (h : NoFive L x y) (t : R) : Cap L (shear x y t) y := by
  intro m b
  have hp : -m ≠ 0 ∨ 1-m*t ≠ 0 := by
    by_cases he : -m=0
    · exact .inr (by have hne := Lean.Grind.Field.zero_ne_one (α := R); grind)
    · exact .inl he
  let l : Equation R := ⟨-m,1-m*t,b,hp⟩
  refine ⟨incidents L x y l,h.bound l,?_⟩
  intro v hv he
  apply mem_incidents.mpr
  refine ⟨hv,?_⟩
  change -m*x v+(1-m*t)*y v=b
  unfold shear at he
  grind
def graph (l : Equation R) (t : R) : R × R :=
  ((-l.A)/(l.B-l.A*t),l.K/(l.B-l.A*t))
private theorem avoid (s : List R) : ∃ t : R, t ∉ s := by
  have h (l : List R) : ∃ m : R, ∀ a ∈ l, a ≤ m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := ih
      by_cases ha : a ≤ m
      · exact ⟨m,List.forall_mem_cons.mpr ⟨ha,hm⟩⟩
      · exact ⟨a,List.forall_mem_cons.mpr
          ⟨by grind,fun b hb => by have := hm b hb; grind⟩⟩
  obtain ⟨m,hm⟩ := h s
  exact ⟨m+1,fun h => by have := hm _ h; grind⟩
theorem common_shear (marks : List M) (eqn : M → Equation R) :
    ∃ t : R, ∀ e ∈ marks, (eqn e).B-(eqn e).A*t ≠ 0 := by
  obtain ⟨t,ht⟩ := avoid (marks.map fun e => (eqn e).B / (eqn e).A)
  refine ⟨t,?_⟩
  intro e he hz
  have hp := (eqn e).proper
  have hne : (eqn e).A ≠ 0 := by
    intro heq
    rw [heq] at hz
    grind
  have hdiv := Lean.Grind.Field.div_mul_cancel (x := (eqn e).B) hne
  have hinv := Lean.Grind.Field.mul_inv_cancel hne
  apply ht
  apply List.mem_map.mpr
  refine ⟨e,he,?_⟩
  have h₁ : (eqn e).B / (eqn e).A * (eqn e).A = t*(eqn e).A := by grind
  have h₂ := congrArg (fun a => a*(eqn e).A⁻¹) h₁
  grind
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem on_graph (x y : V → R) (l : Equation R) {t : R} (h : l.B-l.A*t ≠ 0) (v : V) :
    On x y l v ↔ y v = (graph l t).1 * shear x y t v + (graph l t).2 := by
  have h₁ : (graph l t).1*(l.B-l.A*t) = -l.A := Lean.Grind.Field.div_mul_cancel h
  have h₂ : (graph l t).2*(l.B-l.A*t) = l.K := Lean.Grind.Field.div_mul_cancel h
  have hid : (y v - ((graph l t).1 * shear x y t v + (graph l t).2)) * (l.B-l.A*t) =
      l.A*x v+l.B*y v-l.K := by
    unfold shear
    grind
  unfold On
  constructor
  · intro he
    have hinv := Lean.Grind.Field.mul_inv_cancel h
    have h₃ := congrArg (fun a => a*(l.B-l.A*t)⁻¹) hid
    grind
  · intro he
    rw [he] at hid
    grind
/-- Coordinate form of all points lying on a single parametrized line.
The direction may be zero, consistent with the collinearity predicate. -/
def Parametric (x y : V → R) (U : List V) : Prop :=
  ∃ X Y dx dy : R, ∀ v ∈ U, ∃ t : R, x v = t*dx+X ∧ y v = t*dy+Y
/-- A line determined by a base and nonzero direction. -/
structure ParamLine (R : Type) [Lean.Grind.Field R] where
  X : R
  Y : R
  dx : R
  dy : R
  proper : dx ≠ 0 ∨ dy ≠ 0
def ParamLine.atPoint (l : ParamLine R) (x y : V → R) (v : V) : Prop :=
  ∃ t : R, x v = t*l.dx+l.X ∧ y v = t*l.dy+l.Y
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
def ParamLine.equation (l : ParamLine R) : Equation R :=
  ⟨l.dy,-l.dx,l.dy*l.X-l.dx*l.Y,by have := l.proper; grind⟩
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem cancel_nonzero {a b d : R} (h : d ≠ 0) (he : a*d=b*d) : a=b := by
  have hi := Lean.Grind.Field.mul_inv_cancel h
  have := congrArg (fun w => w*d⁻¹) he
  grind
theorem ParamLine.atPoint_iff (l : ParamLine R) (v : V) :
    l.atPoint x y v ↔ On x y l.equation v := by
  unfold On equation
  simp only
  constructor
  · rintro ⟨t,hx,hy⟩
    rw [hx,hy]
    grind
  · intro h
    rcases l.proper with hn | hn
    · let t := (x v-l.X)/l.dx
      have ht : t*l.dx = x v-l.X := Lean.Grind.Field.div_mul_cancel hn
      refine ⟨t,by grind,?_⟩
      apply cancel_nonzero hn
      grind
    · let t := (y v-l.Y)/l.dy
      have ht : t*l.dy = y v-l.Y := Lean.Grind.Field.div_mul_cancel hn
      refine ⟨t,?_,by grind⟩
      apply cancel_nonzero hn
      grind
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem parametric_noFive
    (h : ∀ U : List V, U.Sublist L → U.length = 5 → ¬Parametric x y U) :
    NoFive L x y := by
  intro U hu hn l hall
  apply h U hu hn
  rcases l.proper with hp | hp
  · refine ⟨l.K/l.A,0,(-l.B)/l.A,1,?_⟩
    intro v hv
    have h₁ := Lean.Grind.Field.div_mul_cancel (x := l.K) hp
    have h₂ := Lean.Grind.Field.div_mul_cancel (x := -l.B) hp
    have he := hall v hv
    unfold On at he
    refine ⟨y v,?_,by grind⟩
    apply cancel_nonzero hp
    grind
  · refine ⟨0,l.K/l.B,1,(-l.A)/l.B,?_⟩
    intro v hv
    have h₁ := Lean.Grind.Field.div_mul_cancel (x := l.K) hp
    have h₂ := Lean.Grind.Field.div_mul_cancel (x := -l.A) hp
    have he := hall v hv
    unfold On at he
    refine ⟨x v,by grind,?_⟩
    apply cancel_nonzero hp
    grind
noncomputable def lineHits (L : List V) (x y : V → R) (l : ParamLine R) : List V := by
  classical
  exact L.filter fun v => decide (l.atPoint x y v)
theorem lineHits_eq (L : List V) (x y : V → R) (l : ParamLine R) :
    lineHits L x y l = incidents L x y l.equation := by
  classical
  have h : (fun v => decide (l.atPoint x y v)) =
      (fun v => decide (On x y l.equation v)) := by
    funext v
    simp only [ParamLine.atPoint_iff]
  exact congrArg (fun f => L.filter f) h
end CapPlane101
end

/- CapProjection101 -/
section
namespace CapProjection101
open Lean.Grind CapChart101 CapRoles101
variable {R V I : Type} [Lean.Grind.Field R]
variable {s : List V} {l : List I} {q q' : I → Quad V} {x y X Y U W : V → R}
structure Data (s : List V) (l : List I) (q : I → Quad V) (x y : V → R) : Prop where
  cap : Cap s x y
  vertices : s.Nodup
  edges : l.Nodup
  members : ∀ e ∈ l, (q e).InList s
  dist : ∀ e ∈ l, (q e).Distinct
  uniq : PairUnique l q
  inj : ∀ e ∈ l, ∀ a b, (q e).Uses a → (q e).Uses b → x a=x b → a=b
  inc : ∀ e ∈ l, ∃ m b, ∀ v, (q e).Uses v → y v=m*x v+b
theorem Data.mem (h : Data s l q x y) {e : I} (he : e ∈ l) {v : V} (hv : (q e).Uses v) :
    v ∈ s := by
  have hm := h.members e he
  unfold Quad.InList at hm
  unfold Quad.Uses at hv
  grind
end CapProjection101
end

/- CapRecords101 -/
section
namespace CapRecords101
open Lean.Grind CapChart101 CapRoles101    CapProjection101  CapPlane101
variable {R V I : Type} [Lean.Grind.Field R]
def Points (s : List V) (x y : V → R) :=
  ∀ a ∈ s, ∀ b ∈ s, x a=x b → y a=y b → a=b
def Through (L : ParamLine R) (a b : R) :=
  ∃ t : R, a=t*L.dx+L.X ∧ b=t*L.dy+L.Y
def Lines (l : List I) (L : I → ParamLine R) :=
  ∀ e ∈ l, ∀ f ∈ l, (∀ a b, Through (L e) a b ↔ Through (L f) a b) → e=f
structure Raw (s : List V) (l : List I) (L : I → ParamLine R) (x y : V → R) : Prop where
  vertices : s.Nodup
  distinct : Points s x y
  cap : ∀ U : List V, U.Sublist s → U.length = 5 → ¬Parametric x y U
  ids : l.Nodup
  lines : Lines l L
  four : ∀ e ∈ l, (lineHits s x y (L e)).length = 4
def ArrayOf (s : List V) (l : List I) (L : I → ParamLine R)
    (x y : V → R) (q : I → Quad V) :=
  ∀ e ∈ l, lineHits s x y (L e) = [(q e).a,(q e).b,(q e).c,(q e).d]
variable {s : List V} {l : List I} {L : I → ParamLine R} {q : I → Quad V} {x y X Y : V → R}
omit [Lean.Grind.Field R] in
theorem four_list (s : List V) (h : s.length=4) :
    ∃ q : Quad V, s=[q.a,q.b,q.c,q.d] := by
  match s with
  | [a,b,c,d] => exact ⟨⟨a,b,c,d⟩,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h
theorem Raw.array (h : Raw s l L x y) (hs : 0 < s.length) :
    ∃ q, ArrayOf s l L x y q := by
  classical
  obtain ⟨z,_⟩ := List.exists_mem_of_length_pos hs
  let f := fun e (he : e ∈ l) => four_list _ (h.four e he)
  let w := fun e => if he : e ∈ l then Classical.choose (f e he) else (⟨z,z,z,z⟩ : Quad V)
  refine ⟨w,?_⟩
  intro e he
  simp only [w,dif_pos he]
  exact Classical.choose_spec (f e he)
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
theorem ArrayOf.hit (h : ArrayOf s l L x y q) {e : I} (he : e ∈ l) {v : V} :
    (q e).Uses v ↔ v ∈ s ∧ On x y (L e).equation v := by
  rw [← mem_incidents,← lineHits_eq,h e he]
  simp [Quad.Uses]
theorem ArrayOf.distinct (h : ArrayOf s l L x y q) (hs : s.Nodup)
    {e : I} (he : e ∈ l) : (q e).Distinct := by
  have hd := hs.sublist (incidents_sublist s x y (L e).equation)
  rw [← lineHits_eq,h e he] at hd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at hd
  unfold Quad.Distinct
  grind
theorem ArrayOf.members (h : ArrayOf s l L x y q)
    {e : I} (he : e ∈ l) : (q e).InList s :=
  ⟨((h.hit he).mp (.inl rfl)).1,((h.hit he).mp (.inr (.inl rfl))).1,
    ((h.hit he).mp (.inr (.inr (.inl rfl)))).1,
    ((h.hit he).mp (.inr (.inr (.inr rfl)))).1⟩
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem Points.shear (h : Points s x y) (t : R) : Points s (CapPlane101.shear x y t) y := by
  intro a ha b hb hx hy
  unfold CapPlane101.shear at hx
  exact h a ha b hb (by grind) hy
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
private theorem cancel {a b c : R} (hc : c ≠ 0) (hh : a*c=b*c) : a=b := by
  have := Lean.Grind.Field.mul_inv_cancel hc
  have := congrArg (fun z => z*c⁻¹) hh
  grind
theorem graph_equiv (L : ParamLine R) {t : R}
    (h : L.equation.B-L.equation.A*t ≠ 0) (a b : R) :
    Through L a b ↔ b=(graph L.equation t).1*(a+t*b)+(graph L.equation t).2 := by
  let X := fun _ : Unit => a
  let Y := fun _ : Unit => b
  exact (L.atPoint_iff (x := X) (y := Y) ()).trans (on_graph X Y _ h ())
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem distinct_slopes {p u : R × R} {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (h : Points s x y) (hne : a ≠ b)
    (h₁ : y a=p.1*x a+p.2) (h₂ : y b=p.1*x b+p.2)
    (h₃ : y a=u.1*x a+u.2) (h₄ : y b=u.1*x b+u.2) : p=u := by
  have hx : x a-x b ≠ 0 := by
    intro hz
    have he : x a=x b := by grind
    rw [he] at h₁
    exact hne (h a ha b hb he (by grind))
  have hm : p.1=u.1 := cancel hx (by grind)
  rw [hm] at h₁
  exact Prod.ext hm (by grind)
theorem Raw.data (h : Raw s l L x y) (hq : ArrayOf s l L x y q) :
    ∃ t, Data s l q (shear x y t) y := by
  obtain ⟨t,ht⟩ := common_shear l (fun e => (L e).equation)
  let X := shear x y t
  let g := fun e => graph (L e).equation t
  have hi (e : I) (he : e ∈ l) (v : V) (hv : (q e).Uses v) :
      y v=(g e).1*X v+(g e).2 :=
    (on_graph x y _ (ht e he) v).mp ((hq.hit he).mp hv).2
  have hp : Points s X y := h.distinct.shear t
  refine ⟨t,(parametric_noFive h.cap).shear_cap t,h.vertices,h.ids,
    fun e he => hq.members he,fun e he => hq.distinct h.vertices he,?_,?_,
    fun e he => ⟨(g e).1,(g e).2,hi e he⟩⟩
  · intro e he f hf a b hne ha hb ha' hb'
    have hy : g e=g f := distinct_slopes ((hq.hit he).mp ha).1 ((hq.hit he).mp hb).1 hp
      hne (hi e he a ha) (hi e he b hb) (hi f hf a ha') (hi f hf b hb')
    apply h.lines e he f hf
    intro A B
    rw [graph_equiv (L e) (ht e he),graph_equiv (L f) (ht f hf)]
    unfold g at hy
    rw [hy]
  · intro e he a b ha hb hx
    have ha' := hi e he a ha
    have hb' := hi e he b hb
    change X a=X b at hx
    rw [hx] at ha'
    exact hp a ((hq.hit he).mp ha).1 b ((hq.hit he).mp hb).1 hx (by grind)
/-- Elements of the dual physical plane are (m,b). The carrier of an
original point v is b=Y(v)-X(v)m. -/
def Touch (X Y : V → R) (w : R × R) (v : V) := Y v=w.1*X v+w.2
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem exact_hits (h : Data s l q X Y) {e : I} (he : e ∈ l) {w : R × R}
    (hw : ∀ v, (q e).Uses v → Touch X Y w v) :
    ∀ v ∈ s, Touch X Y w v ↔ (q e).Uses v := by
  intro v hv
  refine ⟨?_,hw v⟩
  intro ht
  apply Classical.byContradiction
  intro hn
  let u := q e
  let t := [v,u.a,u.b,u.c,u.d]
  have hd : t.Nodup := by
    have hh : u.Distinct := h.dist e he
    change ¬u.Uses v at hn
    unfold Quad.Distinct at hh
    unfold Quad.Uses at hn
    simp only [t,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  obtain ⟨ls,hl,hc⟩ := h.cap w.1 w.2
  have hsub : t ⊆ ls := by
    intro p hp
    have hp' : p=v ∨ (q e).Uses p := by
      simp only [t,u,List.mem_cons,List.not_mem_nil] at hp
      unfold Quad.Uses
      grind
    rcases hp' with rfl|h'
    · exact hc p hv ht
    · exact hc p (h.mem he h') (hw p h')
  have hh := hd.length_le_of_subset hsub
  change 5 ≤ ls.length at hh
  omega
end CapRecords101
end

/- CapSupply101 -/
section
namespace CapSupply101
open Lean.Grind CapChart101 CapRoles101     CapProjection101  CapRecords101            CapPlane101
variable {V I R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] {η A : R} {D d m₀ m : Nat}
/-- The raw record witness remains available at every later stage. -/
structure Original (V I R : Type) [Lean.Grind.Field R] where
  s : List V
  lines : List I
  L : I → ParamLine R
  x : V → R
  y : V → R
  raw : Raw s lines L x y
end CapSupply101
end

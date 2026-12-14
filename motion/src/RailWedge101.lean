import RailStroke101
import AbelSelect101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {P F : List (K×K)} {E T : List (Edge K)}
  {e f g i : Edge K} {v w : K×K} {u s t : K} {a : Bool}

def lifts (e f : Edge K) := e.l=f.l ∧ f.L.1<e.L.1

def openStop (e f : Edge K) (v : K×K) :=
   e.l.1<v.1 ∧ e.atX v.1≤v.2 ∧ v.2≤f.atX v.1

structure Stop (P : List (K×K)) (E : List (Edge K)) (e f : Edge K)
    (v : K×K) (a : Bool) : Prop where
  lower : e∈E
  upper : f∈E
  lt : lifts e f
  least : ∀g∈E,lifts e g → g.L.1≤f.L.1
  atV : v∈P
  stop : openStop e f v
  before : ∀w∈P,openStop e f w→ v.1≤w.1
  intent : (a=true → v.2<f.atX v.1) ∧ (a=false → e.atX v.1<v.2)

theorem leads (p : Valid P e) (q : Valid P f) (j : lifts e f) (g : e.l.1<s) :
    e.atX s<f.atX s := by
  have r := p.start
  have u := q.start
  rw [←j.1] at u
  have := OrderedRing.mul_pos (show 0<s-e.l.1 by grind)
    (show 0<e.L.1-f.L.1 by have := j.2;grind)
  unfold Edge.atX ht at *
  grind

theorem edges (p : Valid P e) (q : Valid P f) (j : lifts e f) :
    openStop e f e.r ∧ openStop e f f.r := by
  have h := p.lt
  have i : e.l.1<f.r.1 := by rw [j.1];exact q.lt
  have := p.stop; have := q.stop
  have := leads p q j h
  have := leads p q j i
  unfold openStop; grind

theorem exists_stop (val : ∀g∈E,Valid P g) (m : e∈E) (c : ∃f∈E,lifts e f) :
    ∃f v a, Stop P E e f v a := by
  obtain ⟨f,hf,h,fc⟩ := Ordered.least _ (fun g => -g.L.1) c
  have p := val e m
  have q := val f hf
  obtain ⟨v,hv,ok,b⟩ := Ordered.least (l:=P) (openStop e f) Prod.fst
    ⟨e.r,p.right,(edges p q h).1⟩
  refine ⟨f,v,decide (v.2<f.atX v.1),m,hf,h,fun g hg p => ?_,hv,ok,b,?_⟩
  · have := fc g hg p
    grind
  have := leads p q h ok.1
  grind

theorem Stop.ends (j : Stop P E e f v a) (val : ∀g∈E,Valid P g) :
    v.1≤e.r.1 ∧ v.1≤f.r.1 := by
  have p := val _ j.lower
  have q := val _ j.upper
  have a := edges p q j.lt
  exact ⟨j.before _ p.right a.1,j.before _ q.right a.2⟩

omit [OrderedRing K] in
theorem Stop.gap (j : Stop P E e f v a) (k : Stop P E i g v a) : e.atX v.1<g.atX v.1 := by
  have := j.intent; have := k.intent
  have := j.stop.2; have := k.stop.2
  cases a <;> grind

theorem Stop.outside (j : Stop P E e f v a) (k : Stop P E i g v a)
    (val : ∀g∈E,Valid P g) (no : Quiet E) (lt : e.l.1<i.l.1) : False := by
  have r := j.ends val
  have u := k.ends val
  have z := k.stop.1
  have t := j.lt.1; have y := k.lt.1
  have a := (val _ k.lower).start
  have b := (val _ k.upper).start
  by_cases h : i.l.2<e.atX i.l.1
  · have w := no_swap (no _ k.upper _ j.lower) (by grind) (by grind) u.2 r.1 z (by grind)
    have := j.gap k
    grind
  by_cases h' : f.atX i.l.1<i.l.2
  · have w := no_swap (no _ j.upper _ k.lower) (by grind) (by grind) r.2 u.1 z (by grind)
    have := k.gap j
    grind
  have := j.before i.l (val _ k.lower).left ⟨lt,by grind,by grind⟩
  grind

theorem Stop.unique (j : Stop P E e f v a) (k : Stop P E i g v a)
    (val : ∀g∈E,Valid P g) (no : Quiet E) : e=i := by
  have common : e.l.1=i.l.1 := by
    have n := j.outside k val no
    have p := k.outside j val no
    grind
  have a : e.l.2≤i.l.2 := by
    apply Classical.byContradiction; intro bad
    have h := (val _ j.lower).start
    have y := (val _ k.upper).start
    have w := no_swap (no _ k.upper _ j.lower) (by have := k.lt.1;grind) (Std.le_refl _)
      (k.ends val).2 (j.ends val).1 j.stop.1 (by have := k.lt.1;grind)
    have := j.gap k
    grind
  have b : i.l.2≤e.l.2 := by
    apply Classical.byContradiction; intro bad
    have h := (val _ k.lower).start
    have y := (val _ j.upper).start
    have w := no_swap (no _ j.upper _ k.lower) (by have := j.lt.1;grind) (Std.le_refl _)
      (j.ends val).2 (k.ends val).1 k.stop.1 (by have := j.lt.1;grind)
    have := k.gap j
    grind
  have base : e.l=i.l := Prod.ext common (by grind)
  have q (l m n : Edge K) (p : Stop P E l m v ‹Bool›)
      (ne : n∈E) (lo : lifts l n) (t : n.atX v.1<m.atX v.1) : False := by
    have le := p.least _ ne lo
    have u := (val _ p.upper).start
    have w := (val _ ne).start
    rw [←lo.1] at w
    rw [←p.lt.1] at u
    have := OrderedRing.mul_nonneg (show 0≤v.1-l.l.1 by have := p.stop.1;grind)
      (show 0≤m.L.1-n.L.1 by grind)
    unfold Edge.atX ht at *
    grind
  have x : i.L.1=e.L.1 := by
    have h : ¬i.L.1<e.L.1 := fun lt => q e f i j k.lower ⟨base,lt⟩ (k.gap j)
    have b : ¬e.L.1<i.L.1 := fun lt => q i g e k j.lower ⟨base.symm,lt⟩ (j.gap k)
    grind
  have b := (val _ j.lower).start
  have z := (val _ k.lower).start
  rw [←base] at z
  apply (val _ j.lower).unique (val _ k.lower) _ base
  unfold Edge.atX ht at b z
  rw [x] at z
  exact Prod.ext x.symm (by grind)

end
end Array101.Rail
#print axioms Array101.Rail.Stop.unique
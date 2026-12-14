import Std
/- Finite-rank secant rings need only the following elementary choice lemma.
   Tower induction gives the maximal partial map, with no imported basis lemma. -/
namespace Aperture101.Trace
open Classical

section Tower
variable {A : Type} (le : A → A → Prop)
  (refl : ∀ x, le x x)
  (trans : ∀ {x y z}, le x y → le y z → le x z)
  (anti : ∀ {x y}, le x y → le y x → x=y)
  (sup : (A → Prop) → A) (step : A → A)

def Chain (C : A → Prop) : Prop :=
  ∀ x, C x → ∀ y, C y → le x y ∨ le y x

inductive Tower : A → Prop
| up {x} : Tower x → Tower (step x)
| limit (C : A → Prop) : Chain le C → (∀ x, C x → Tower x) → Tower (sup C)

variable
  (ub : ∀ C, Chain le C → ∀ x, C x → le x (sup C))
  (lb : ∀ C, Chain le C → ∀ x, (∀ y, C y → le y x) → le (sup C) x)
  (inc : ∀ x, le x (step x))

def Basic (x : A) : Prop := ∀ y, Tower le sup step y → le y x → x≠y → le (step y) x

include refl trans ub lb inc in
theorem split {x : A} (bx : Basic le sup step x) (y) (hy : Tower le sup step y) :
    le y x ∨ le (step x) y := by
  induction hy with
  | @up y h ih =>
    rcases ih with p|q
    · by_cases eq : x=y
      · exact .inr (by rw [eq]; exact refl _)
      · exact .inl (bx _ h p eq)
    · exact .inr (trans q (inc _))
  | limit C hc _ ih =>
    by_cases k : ∀ y, C y → le y x
    · exact .inl (lb _ hc _ k)
    · apply Or.inr
      apply Classical.byContradiction
      intro no
      exact k fun y h => (ih y h).resolve_right (fun q => no (trans q (ub _ hc y h)))

include refl trans anti ub lb inc in
theorem basic (x) (hx : Tower le sup step x) : Basic le sup step x := by
  induction hx with
  | @up x _ ih =>
    intro y hy p ne
    rcases split le refl @trans sup step ub lb inc ih _ hy with yx|xy
    · by_cases e : x=y
      · rw [←e];exact refl _
      · exact trans (ih _ hy yx e) (inc _)
    · exact (ne (anti xy p)).elim
  | limit C hc _ ih =>
    intro y hy p ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply anti _ p
    apply lb _ hc y
    intro z hz
    have h := ih z hz
    rcases split le refl @trans sup step ub lb inc h y hy with yz | zy
    · by_cases eq : z=y
      · rw [eq];exact refl _
      · exact (no (trans (h _ hy yz eq) (ub _ hc z hz))).elim
    · exact trans (inc _) zy

include refl trans anti ub lb inc in
theorem fixed : ∃ x, step x=x := by
  let C := Tower le sup step
  have ch : Chain le C := by
    intro x hx y hy
    have h := basic le refl @trans @anti sup step ub lb inc x hx
    rcases split le refl @trans sup step ub lb inc h y hy with yx|xy
    · exact .inr yx
    · exact .inl (trans (inc _) xy)
  have m : C (sup C) := .limit C ch (fun _ h => h)
  exact ⟨_,anti (ub C ch _ (.up m)) (inc _)⟩

end Tower
end Aperture101.Trace
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

/-- No algebra import: subfield of the chosen field, by membership predicate. -/
structure Base (S : K→Prop) : Prop where
  zero : S 0
  one : S 1
  sub : ∀ {x y}, S x → S y → S (x-y)
  mul : ∀ {x y}, S x → S y → S (x*y)
  inv : ∀ {x}, S x → x≠0 → S x⁻¹

variable {S : K → Prop}

theorem Base.add (B : Base S) {x y} (a : S x) (b : S y) : S (x+y) := by
  rw [show x+y=x-(0-y) by grind];exact B.sub a (B.sub B.zero b)

structure Map (S : K → Prop) where
  get : K → K
  sub : ∀ x y, get (x-y)=get x-get y
  mul : ∀ {x}, S x → ∀ y, get (x*y)=x*get y

structure Chart (S : K→Prop) where
  hit : K → K → Prop
  zero : hit 0 0
  val : ∀ {x y}, hit x y → S y
  unique : ∀ {x y z}, hit x y → hit x z → y=z
  sub : ∀ {x y u v}, hit x y → hit u v → hit (x-u) (y-v)
  mul : ∀ {x y c}, S c → hit x y → hit (c*x) (c*y)

namespace Chart

def Inc (u v : Chart S) := ∀ x y, u.hit x y → v.hit x y

theorem rfl' (u : Chart S) : Inc u u := fun _ _ h => h

theorem trans {u v w : Chart S} (f : Inc u v) (g : Inc v w) : Inc u w :=
  fun x y h => g x y (f x y h)

theorem anti {u v : Chart S} (f : Inc u v) (g : Inc v u) : u=v := by
  cases u;cases v;congr
  exact funext fun x => funext fun y => propext ⟨f x y,g x y⟩

theorem add (p : Chart S) {x y u v} (a : p.hit x y) (b : p.hit u v) :
    p.hit (x+u) (y+v) := by
  rw [show x+u=x-(0-u) by grind,show y+v=y-(0-v) by grind]
  exact p.sub a (p.sub p.zero b)

/-- Extend at a fresh vector by prescribing any value in the base field. -/
def adjoin (p : Chart S) (B : Base S) (a b : K) (sb : S b)
    (fresh : ∀ y, ¬ p.hit a y) : Chart S where
  hit x y := ∃ c, S c ∧ p.hit (x-c*a) (y-c*b)
  zero := ⟨0,B.zero,by rw [show 0-0*a=0 by grind,show 0-0*b=0 by grind];exact p.zero⟩
  val := by
    rintro x y ⟨c,sc,m⟩
    have k := B.add (p.val m) (B.mul sc sb)
    rwa [show y-c*b+c*b=y by grind] at k
  unique := by
    rintro x y z ⟨c,sc,u⟩ ⟨d,sd,v⟩
    by_cases h : d-c=0
    · rw [show d=c by grind] at v
      have := p.unique u v
      grind
    · have k := p.mul (B.inv (B.sub sd sc) h) (p.sub u v)
      rw [show (d-c)⁻¹*((x-c*a)-(x-d*a))=a by grind] at k
      exact (fresh _ k).elim
  sub := by
    rintro x y u v ⟨c,sc,g⟩ ⟨d,sd,h⟩
    refine ⟨c-d,B.sub sc sd,?_⟩
    rw [show (x-u)-(c-d)*a=(x-c*a)-(u-d*a) by grind,
      show (y-v)-(c-d)*b=(y-c*b)-(v-d*b) by grind]
    exact p.sub g h
  mul := by
    rintro x y t st ⟨c,sc,g⟩
    refine ⟨t*c,B.mul st sc,?_⟩
    rw [show t*x-t*c*a=t*(x-c*a) by grind,show t*y-t*c*b=t*(y-c*b) by grind]
    exact p.mul st g

theorem before (p : Chart S) (B : Base S) (a b : K) (sb : S b)
    (fresh : ∀ y, ¬ p.hit a y) : Inc p (p.adjoin B a b sb fresh) :=
  fun x y h => ⟨0,B.zero,by rw [show x-0*a=x by grind,show y-0*b=y by grind];exact h⟩

theorem after (p : Chart S) (B : Base S) (a b : K) (sb : S b)
    (fresh : ∀ y, ¬ p.hit a y) : (p.adjoin B a b sb fresh).hit a b :=
  ⟨1,B.one,by rw [show a-1*a=0 by grind,show b-1*b=0 by grind];exact p.zero⟩

end Chart


namespace Chart
variable (p : Chart S)
abbrev Over := {q : Chart S // Inc p q}
def over (q r : p.Over) := Inc q.val r.val

structure Complete (q : Chart S) : Prop where
  total : ∀ x, ∃ y, q.hit x y

def unionHit (C : p.Over → Prop) (x y : K) : Prop := p.hit x y ∨ ∃ q, C q ∧ q.val.hit x y

theorem together {C : p.Over → Prop} (h : Chain p.over C)
    {x y u v : K} (a : p.unionHit C x y) (b : p.unionHit C u v) :
    ∃ q : p.Over, (q.val=p ∨ C q) ∧ q.val.hit x y ∧ q.val.hit u v := by
  rcases a with a|⟨q,cq,a⟩ <;> rcases b with b|⟨r,cr,b⟩
  · exact ⟨⟨p,p.rfl'⟩,.inl rfl,a,b⟩
  · exact ⟨r,.inr cr,r.property _ _ a,b⟩
  · exact ⟨q,.inr cq,a,q.property _ _ b⟩
  · rcases h q cq r cr with qr | rq
    · exact ⟨r,.inr cr,qr _ _ a,b⟩
    · exact ⟨q,.inr cq,a,rq _ _ b⟩

def union (C : p.Over → Prop) (h : Chain p.over C) : Chart S where
  hit := p.unionHit C
  zero := .inl p.zero
  val := by
    rintro _ _ (a|⟨q,_,a⟩)
    · exact p.val a
    · exact q.val.val a
  unique := by
    intro x y z a b
    obtain ⟨q,_,m,n⟩ := p.together h a b
    exact q.val.unique m n
  sub := by
    intro x y u v a b
    obtain ⟨q,m,a',b'⟩ := p.together h a b
    have k := q.val.sub a' b'
    rcases m with eq|cq
    · rw [eq] at k;exact .inl k
    · exact .inr ⟨q,cq,k⟩
  mul := by
    rintro _ _ _ sc (a|⟨q,cq,a⟩)
    · exact .inl (p.mul sc a)
    · exact .inr ⟨q,cq,q.val.mul sc a⟩

def top (C : p.Over → Prop) : p.Over :=
  if h : Chain p.over C then ⟨p.union C h,fun _ _ a => .inl a⟩ else ⟨p,p.rfl'⟩

theorem le_top (C : p.Over → Prop) (h : Chain p.over C) (q) (cq : C q) :
    p.over q (p.top C) := by
  rw [top,dif_pos h]
  exact fun _ _ a => .inr ⟨q,cq,a⟩

theorem top_le (C : p.Over → Prop) (h : Chain p.over C) (r : p.Over)
    (ub : ∀ q, C q → p.over q r) : p.over (p.top C) r := by
  rw [top,dif_pos h]
  rintro x y (a|⟨q,cq,a⟩)
  · exact r.property _ _ a
  · exact ub q cq _ _ a

theorem finish (B : Base S) : ∃ q : p.Over, Complete q.val := by
  apply Classical.byContradiction
  intro no
  have grow (q : p.Over) : ∃ r : p.Over, p.over q r ∧ r≠q := by
    have miss : ∃ x, ∀ y, ¬q.val.hit x y := by
      apply Classical.byContradiction
      intro nope
      exact no ⟨q,⟨fun x => Classical.byContradiction fun v =>
        nope ⟨x,fun y h => v ⟨y,h⟩⟩⟩⟩
    obtain ⟨a,m⟩ := miss
    have h := q.val.before B _ _ B.zero m
    let r : p.Over := ⟨_,trans q.property h⟩
    refine ⟨r,h,?_⟩
    intro eq
    have k : r.val.hit a 0 := q.val.after B _ _ B.zero m
    rw [eq] at k
    exact m _ k
  let f (q : p.Over) := (grow q).choose
  obtain ⟨q,h⟩ := fixed p.over (fun z => z.val.rfl') (fun a b => trans a b)
    (fun a b => Subtype.ext (anti a b)) p.top f p.le_top p.top_le (fun z => (grow z).choose_spec.1)
  exact (grow q).choose_spec.2 h

theorem extend (B : Base S) :
    ∃ f : Map S, (∀ x, S (f.get x)) ∧ ∀ x y, p.hit x y → f.get x=y := by
  obtain ⟨q,h⟩ := p.finish B
  let f (x : K) := (h.total x).choose
  have r (x) : q.val.hit x (f x) := (h.total x).choose_spec
  exact ⟨⟨f,fun x y => q.val.unique (r _) (q.val.sub (r x) (r y)),
    fun sx y => q.val.unique (r _) (q.val.mul sx (r y))⟩,
    fun x => q.val.val (r x),fun _ _ a => q.val.unique (r _) (q.property _ _ a)⟩

end Chart


theorem project (B : Base S) {c : K} (ne : c ≠ 0) :
    ∃ f : Map S, (∀ x, S (f.get x)) ∧ f.get c=1 := by
  let O : Chart S := {
    hit := fun x y => x=0 ∧ y=0
    zero := ⟨rfl,rfl⟩
    val := fun h => h.2.symm ▸ B.zero
    unique := fun a b => a.2.trans b.2.symm
    sub := by intros;grind
    mul := by intros;grind }
  have fresh : ∀ y, ¬ O.hit c y := fun _ h => ne h.1
  obtain ⟨f,v,h⟩ := (O.adjoin B c _ B.one fresh).extend B
  exact ⟨f,v,h _ _ (O.after B c _ B.one fresh)⟩

namespace Map
def id (S : K → Prop) : Map S where
  get := fun x => x
  sub := by intros;rfl
  mul := by intros;rfl

theorem zero (f : Map S) : f.get 0=0 := by
  have h := f.sub 0 0; grind

theorem add (f : Map S) (x y) : f.get (x+y)=f.get x+f.get y := by
  have h := f.sub (x+y) y
  rw [show x+y-y=x by grind] at h;grind

def pull (f : Map S) (c : K) : Map S where
  get x := f.get (c*x)
  sub x y := by rw [show c*(x-y)=c*x-c*y by grind,f.sub]
  mul := by intro x hx y;rw [show c*(x*y)=x*(c*y) by grind,f.mul hx]

def diff (f g : Map S) : Map S where
  get x := f.get x - g.get x
  sub x y := by rw [f.sub,g.sub];grind
  mul := by intro x hx y;rw [f.mul hx,g.mul hx];grind

def times (c : K) (f : Map S) : Map S where
  get x := c*f.get x
  sub x y := by rw [f.sub];grind
  mul := by intro x hx y;rw [f.mul hx];grind

def clear (p : Map S) (c : K) (f : Map S) :=
  f.diff (times (f.get c) p)

theorem clear_get (p : Map S) (hs : ∀ x, S (p.get x)) (c : K) (f : Map S) (d) :
    (clear p c f).get d = f.get (d-p.get d*c) := by
  rw [f.sub,f.mul (hs d)];unfold clear diff times;simp only;grind

end Map

inductive SumForm (S : K→Prop) : (Map S→K) → Prop
| zero : SumForm S (fun _ => 0)
| term {p} (v c : K) : SumForm S p → SumForm S (fun f => v*f.get c+p f)

variable {p : Map S→K}


def Map.comp (f g : Map S) : Map S where
  get x := f.get (g.get x)
  sub x y := by rw [g.sub,f.sub]
  mul := by intro x hx y;rw [g.mul hx,f.mul hx]

theorem Map.ext {f g : Map S} (h : ∀ x, f.get x = g.get x) : f=g := by
  cases f;cases g;congr;exact funext h

theorem SumForm.diff (h : SumForm S p) (f g : Map S) :
    p (f.diff g)=p f-p g := by
  induction h with
  | zero => grind
  | term v c _ ih => simp only;rw [ih];simp only [Map.diff];grind

theorem SumForm.times (h : SumForm S p) (a : K) (f : Map S) :
    p (Map.times a f)=a*p f := by
  induction h with
  | zero => grind
  | term v c _ ih => simp only;rw [ih];simp only [Map.times];grind

/-- Separation on a finite tensor expression using only projectors to the base. -/
theorem SumForm.projected (h : SumForm S p) (B : Base S)
    (nz : ∃ g : Map S, p g ≠ 0) : ∃ f : Map S, (∀ x, S (f.get x)) ∧ p f≠0 := by
  suffices out : ∀ g : Map S, p g ≠ 0 →
      ∃ f : Map S, (∀ x, S (f.get x)) ∧ p (f.comp g)≠0 by
    obtain ⟨g,v⟩ := nz
    obtain ⟨f,a,b⟩ := out g v
    exact ⟨f.comp g,fun x => a _,b⟩
  clear nz
  induction h with
  | zero => intros;contradiction
  | @term p v c h ih =>
    intro g ng
    simp only at ng ⊢
    by_cases eq : g.get c=0
    · obtain ⟨f,sf,u⟩ := ih g (by intro y;apply ng;rw [eq,y];grind)
      exact ⟨f,sf,by rw [show (f.comp g).get c=0 by change f.get (g.get c)=0; rw [eq,f.zero]];grind⟩
    obtain ⟨a,sa,hc⟩ := project B eq
    by_cases done : v*(a.comp g).get c + p (a.comp g) ≠ 0
    · exact ⟨a,sa,done⟩
    have u : v + p (a.comp g) = 0 := by
      have := Classical.byContradiction (fun ne => done ne)
      rw [show (a.comp g).get c=1 from hc] at this;grind
    let k := g.diff (Map.times (g.get c) (a.comp g))
    obtain ⟨f,sf,w⟩ := ih k (by unfold k;rw [h.diff,h.times];grind)
    have cmp : f.comp k=(f.comp g).diff (Map.times ((f.comp g).get c) (a.comp g)) := by
      apply Map.ext
      intro i
      change f.get (g.get i-g.get c*a.get (g.get i))=f.get (g.get i)-f.get (g.get c)*a.get (g.get i)
      rw [CommSemiring.mul_comm (g.get c),f.sub,f.mul (sa _)];grind
    rw [cmp,h.diff,h.times] at w
    exact ⟨f,sf,by grind⟩

end
end Aperture101.Trace

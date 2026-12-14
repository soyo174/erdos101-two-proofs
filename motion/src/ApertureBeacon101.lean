import ApertureStoryboard101
/- Actual no-five charts synchronized with every strict cut in the limiting child centres. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

def serial (t:List (Quad V)) (w Z:Quad V→K×K):=
   (∀e∈t,∀f∈t,(w e).1<(w f).1→(Z e).1<(Z f).1) ∨
   (∀e∈t,∀f∈t,(w e).1<(w f).1→(Z f).1<(Z e).1)

structure Shot (R:K) (D:Nat) (t:List (Quad V)) (x:V→K) (w:Quad V→K×K)
    (ε:K) (s:List V) (a b:V→K) (Z:Quad V→K×K) :Prop where
  raw:Raw s t a b Z R
  den:s.length^2≤D*t.length
  sweep:serial t w Z
  near:∀e∈t,∀i,Hit dots e i→Box ε (a i-x i)

theorem straight {p:Quad V} {scale:Nat→K}
    (g:Array101.OrderCut.Normal A t W w p scale) :
    A.p (fun n=>serial t w (W n)):=by
  let value:=fun n e=>((W n e).1-(W n p).1)*scale n
  have before:A.p (fun n=>∀e∈t,∀f∈t,(w e).1<(w f).1→value n e<value n f):=by
    apply A.every;intro e he;apply A.every;intro f hf
    by_cases o:(w e).1<(w f).1
    · rcases A.side (fun n=>value n e<value n f) with r|r
      · exact A.more r fun _ j _=>j
      have:= compare_limit (g _ hf).1 (g _ he).1 (A.more r fun _ j=>by unfold value at j;grind)
      grind
    exact A.all (fun _ v=>(o v).elim)
  refine A.more before ?_
  intro n h
  by_cases k:0≤scale n
  · left
    intro e r f g d
    have:=h e r f g d
    apply Classical.byContradiction
    intro b
    have:=OrderedRing.mul_le_mul_of_nonneg_right (show (W n f).1≤(W n e).1 by grind) k
    unfold value at *
    grind
  right
  intro e r f g d
  have:=h e r f g d
  apply Classical.byContradiction
  intro b
  have:=OrderedRing.mul_le_mul_of_nonneg_right (show (W n e).1≤(W n f).1 by grind)
    (show 0≤ -scale n by grind)
  unfold value at *
  grind

theorem Spray.flash (p:Spray A R H D I t x y w X Y W)
    (h:0<ε):∃s a b Z,Shot R D t x w ε s a b Z:=by
  obtain ⟨_,_,ng⟩:=p.normal
  have q:A.p (fun n=>∀e∈t,∀i,Hit dots e i→Box ε (X n i-x i)):=by
    apply A.every
    intro e he
    have g:=p.sample.slope e he
    apply A.more (A.both (g e.a (.inl rfl) ε h)
      (A.both (g e.b (.inr (.inl rfl)) ε h)
      (A.both (g e.c (.inr (.inr (.inl rfl))) ε h) (g e.d (.inr (.inr (.inr rfl))) ε h))))
    intro n f i b
    change e.a=i ∨ e.b=i ∨ e.c=i ∨ e.d=i at b
    grind
  obtain ⟨n,⟨s,r,d,_⟩,k,j⟩:=Ultra.exists_at (A.both p.native_chart (A.both (straight ng) q))
  exact ⟨_,_,_,_,r,d,k,j⟩

def Slender (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (F:Quad V→K) :=
  ∀i:V,(∀e∈t,∀f∈t,q e=i→q f=i→F e<F f→(w e).1<(w f).1) ∨
    (∀e∈t,∀f∈t,q e=i→q f=i→F e<F f→(w f).1<(w e).1)

variable {F G:Quad V→K} {L:K→K}

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Slender.reduce (g:Slender t q w F) (o:∀x y:K,L x<L y→x<y):
    Slender t q w (L∘F):=by
  intro i
  exact (g i).imp (fun p _ h _ u a b l=>p _ h _ u a b (o _ _ l))
    (fun p _ h _ u a b l=>p _ h _ u a b (o _ _ l))

theorem Slender.cut (g:Slender t q w F) (r:serial t w Z) (d:K) :
    Ordered t q (ordinal t Z q) (fun e=>F e≤d):=by
  intro i
  rcases g i with u|u <;> rcases r with m|m
  · left;intro e h f k a b p t
    exact Nat.le_of_lt (before h (a.trans b.symm)
      (m _ h _ k (u _ h _ k a b (by grind))))
  · right;intro e h f k a b p t
    exact Nat.le_of_lt (before h (a.trans b.symm)
      (m _ k _ h (u _ k _ h b a (by grind))))
  · right;intro e h f k a b p t
    exact Nat.le_of_lt (before h (a.trans b.symm)
      (m _ h _ k (u _ k _ h b a (by grind))))
  left;intro e h f k a b p t
  exact Nat.le_of_lt (before h (a.trans b.symm)
    (m _ k _ h (u _ h _ k a b (by grind))))

theorem slopes (p:Spray A R H D I t x y w X Y W) (h:∀e,Hit dots e (q e)) (u v z:K) :
    Slender t q w (imageOf w u v z):=by
  intro i
  have e (e:Quad V) (m:e∈t) (s:q e=i) :
      imageOf w u v z e=(u-v*x i)*(w e).1+(v*y i+z):=by
    have r:=p.rows e m i (s ▸ h e)
    unfold imageOf
    unfold On at r
    grind
  by_cases n:0≤u-v*x i
  · left
    intro a m b q f g t
    rw [e _ m f,e _ q g] at t
    apply Classical.byContradiction;intro r
    have:=OrderedRing.mul_le_mul_of_nonneg_left (show (w b).1≤(w a).1 by grind) n
    grind
  right
  intro a m b q f g t
  rw [e _ m f,e _ q g] at t
  apply Classical.byContradiction;intro r
  have:=OrderedRing.mul_le_mul_of_nonneg_left (show (w a).1≤(w b).1 by grind)
    (show 0≤v*x i-u by grind)
  grind

theorem Spray.ordered (p:Spray A R H D I t x y w X Y W)
    (r:serial t w Z) (a b c:K) (o:∀x y:K,L x<L y→x<y) :
    OrderedFieldView t Z (L∘imageOf w a b c) :=
  fun d=>⟨((slopes p (fun _=>.inl rfl) a b c).reduce o).cut r d,
    ((slopes p (fun _=>.inr (.inl rfl)) a b c).reduce o).cut r d⟩

end
end Aperture101.Glint

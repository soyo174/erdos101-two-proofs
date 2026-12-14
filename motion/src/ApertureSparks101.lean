import ApertureBeacon101
/- A single exceptional bound for all small children jointly, including arbitrary monotone coarse grids. -/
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

open Array101.Abel Array101.Abel.Palette
variable {M N:Quad V→K} {S:K→Prop} {L:Nat→List K} {J₀:Nat}
def ReadsWell (t:List (Quad V)) (w:Quad V→K×K) (M:Quad V→K):=
  Slender t Quad.a w M ∧ Slender t Quad.b w M

def BoundedTest (T:K) (M N:Quad V→K) (p:Quad V→Prop) (e:Quad V) :=
  Box T (M e) ∧ Box T (N e) ∧ p e

def anglesAt (x:V→K) (e:Quad V) :Role→K:=fun i=> x (name i e)

theorem hits {Q:Nat} {P:Mobile K}
    (avoid:MobileAvoid V P) (d:0<D) (k:0<B) (q:0<Q)
    (T:K) (rule: K→K→(Role→K)→Prop)
    (pass:∀{U V:K} {θ σ:Role→K} {δ:K},0<δ→rule U V θ→(∀i,Box δ (σ i-θ i))→
      P U V δ (σ .A) (σ .B) (σ .C) (σ .D)) :
    ∃N₀:Nat,∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {M N:Quad V→K},
      Spray A (B:K) H D I t x y w X Y W → N₀<t.length →
      ReadsWell t w M → ReadsWell t w N →
      Q*count t (BoundedTest T M N (fun e=>rule (M e) (N e) (anglesAt x e))) < t.length:=by
  obtain ⟨m,ε,u,f⟩:=avoid (D*Q) B (Nat.mul_pos d q) k T
  refine ⟨m^2,?_⟩
  intro A I H t x y w X Y W M N g l p r
  obtain ⟨s,a,b,Z,h⟩:=g.flash u
  have sz:m≤s.length:=by
    have e:=Physical.sides h.raw.gr
    apply Nat.le_of_not_gt;intro j
    have:=Nat.pow_le_pow_left (Nat.le_of_lt j) 2
    omega
  have hit:=f sz h.raw.gr h.raw.th h.raw.sh h.raw.gp h.raw.bx
    (M:=M) (N:=N) (fun t=>⟨p.1.cut h.sweep t,p.2.cut h.sweep t⟩)
    (fun t=>⟨r.1.cut h.sweep t,r.2.cut h.sweep t⟩) ε u (Std.le_refl _)
  apply Nat.lt_of_mul_lt_mul_left (a:=D)
  rw [←Nat.mul_assoc]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono t ?_))
    (Nat.lt_of_lt_of_le hit ?_)
  · intro e b m
    refine ⟨m.1,m.2.1,pass (σ:=anglesAt a e) u m.2.2 ?_⟩
    intro i
    exact h.near e b _ (by cases i <;> simp [Hit,dots,name])
  rw [←Nat.pow_two];exact h.den

def ThinTask (V:Type) (T:K) (D B Q:Nat) (rule:K→K→(Role→K)→Prop):=
  ∃N₀:Nat,∀ {A:Ultra} {I:Nat} {H:Signal K}
    {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
    {M N:Quad V→K},
    Spray A (B:K) H D I t x y w X Y W → N₀<t.length →
    ReadsWell t w M → ReadsWell t w N →
    Q*count t (BoundedTest T M N (fun e=>rule (M e) (N e) (anglesAt x e))) < t.length

variable {Q:Nat}

theorem small_eyes (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (g:Listed S L) (d:0<D) (b:0<B) (q:0<Q) (T:K) (k:Nat) :
    ThinTask V T D B Q (fun u v θ=>Hiding S L k [u,v] θ):=by
  apply hits (coronets law cg bar cp g k) d b q T (fun u v θ=>Hiding S L k [u,v] θ)
  intro u v θ σ δ p h y
  exact ⟨u,v,θ,h,by unfold Box;grind,by unfold Box;grind,y _,y _,y _,y _⟩

theorem dim_loss (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (g:Listed S L) (d:0<D) (b:0<B) (q:0<Q) (T:K) (k:Nat) :
    ThinTask V T D B Q (fun u v θ=>Crack S L k [u,v] θ ∧ Apart θ):=by
  apply hits (halos law cg bar cp g k) d b q T (fun u v θ=>Crack S L k [u,v] θ ∧ Apart θ)
  intro u v θ σ δ p h y
  exact ⟨u,v,θ,h.1,h.2,by unfold Box;grind,by unfold Box;grind,y _,y _,y _,y _⟩

theorem Spray.reads (p:Spray A R H D I t x y w X Y W)
    (a b c:K) (L:K→K) (o:∀x y:K,L x<L y→x<y) :
    ReadsWell t w (L∘imageOf w a b c) :=
  ⟨(slopes p (fun _=>.inl rfl) a b c).reduce o,
    (slopes p (fun _=>.inr (.inl rfl)) a b c).reduce o⟩

theorem Spray.mosaic (p:Spray A R H D I t x y w X Y W)
    (f g:K→K) (o:∀x y:K,f x<f y→x<y) (o':∀x y:K,g x<g y→x<y) :
    ReadsWell t w (fun e=>f (w e).1) ∧ ReadsWell t w (fun e=>g (w e).2):=by
  have a:=p.reads 1 0 0 f o
  have b:=p.reads 0 1 0 g o'
  have c:f∘imageOf w 1 0 0 = fun e=>f (w e).1:=by funext;unfold imageOf;simp;grind
  have d:g∘imageOf w 0 1 0 = fun e=>g (w e).2:=by funext;unfold imageOf;simp;grind
  rw [c] at a;rw [d] at b
  exact ⟨a,b⟩

end
end Aperture101.Glint

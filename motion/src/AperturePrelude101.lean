import ApertureStaff101
/- Every nonzero per-pencil equation charged, with no exceptional child sites. -/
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

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

def fade (Q d D:Nat):=4*Q*((d+1)*D)

def rebound (x:V→K) (w:Quad V→K×K) (t:List (Quad V)) (L T:K) (Q d k:Nat) (δ:K):=
  ∀{v:List (Quad V)} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K},
    v.Sublist t → Scales v x a₁ a₂ a₃ L T g₁ g₂ g₃ →
    Scored v Quad.a w d k δ g₁ → Scored v Quad.b w d k δ g₂ →
    Scored v Quad.c w d k δ g₃ → Q*v.length<t.length

theorem tally_three {D d n a b c f:Nat} (hs:0<D) (i:4*Q*f<n)
    (j:fade Q d D*a≤fade Q d D*b+(d+1)*D*n)
    (k:fade Q d D*b≤fade Q d D*c+(d+1)*D*n)
    (l:fade Q d D*c≤fade Q d D*f+(d+1)*D*n):
    Q*a<n:=by
  have p:0<(d+1)*D:=Nat.mul_pos (Nat.succ_pos d) hs
  have v:=Nat.mul_lt_mul_of_pos_left i p
  have calc': ∀x,fade Q d D*x=4*((d+1)*D*(Q*x)):=by intro x;unfold fade;grind
  rw [calc',calc'] at j k l
  rw [show (d+1)*D*(4*Q*f)=4*((d+1)*D*(Q*f)) by grind] at v
  exact Nat.lt_of_mul_lt_mul_left (a:=(d+1)*D) (by omega)

theorem prelude (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0<R) (lp:0<Lw) (T:K) (D Q d k:Nat) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
      Spray A R H D I t x y w X Y W → N<t.length → (fade Q d D)^3≤I →
      rebound x w t Lw T Q d k δ:=by
  obtain ⟨N,δ,p,h⟩:=sonata cg bar cp rp lp T D (4*Q) d k d₀ (by omega)
  refine ⟨N,δ,p,?_⟩
  intro A I H t x y w X Y W s n b v a₁ a₂ a₃ g₁ g₂ g₃ l g u₁ u₂ u₃
  rw [Nat.pow_succ,Nat.pow_two] at b
  obtain ⟨A₁,l₁,r₁,c₁⟩:=resonant s b l u₁ (.inl rfl) p
  obtain ⟨A₂,l₂,r₂,c₂⟩:=resonant s b (l₁.trans l) (u₂.sub l₁.subset) (.inr (.inl rfl)) p
  have l₂₁:=l₂.trans l₁
  obtain ⟨A₃,l₃,r₃,c₃⟩:=resonant s b (l₂₁.trans l) (u₃.sub l₂₁.subset) (.inr (.inr (.inl rfl))) p
  have l₃₁:=l₃.trans l₂₁
  exact tally_three d₀ (h s n (l₃₁.trans l) (g.sub l₃₁.subset) (r₁.sub (l₃.trans l₂).subset)
    (r₂.sub l₃.subset) r₃) c₁ c₂ c₃

theorem orchestra (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0<R) (g:Flow V R D H) :
    ∃J:Nat,0<J ∧ ∀L T:K,0<L→∀Q d k:Nat,0<Q→∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free R H J I t x y w X Y W ∧ rebound x w t L T Q d k δ :=by
  obtain ⟨J,p,h⟩:=spray cp g
  refine ⟨J,p,?_⟩
  intro L T u Q d k q
  obtain ⟨z,δ,l,v⟩:=prelude cg bar cp rp u T J Q d k p q
  refine ⟨δ,l,?_⟩
  intro I N
  obtain ⟨t,x,y,w,X,Y,W,j,b⟩:=h (I+(fade Q d J)^3+1) (N+z) (by omega)
  exact ⟨_,_,_,_,_,_,_,by omega,b.trim (by omega),v b (by omega) (by omega)⟩

end
end Aperture101.Glint

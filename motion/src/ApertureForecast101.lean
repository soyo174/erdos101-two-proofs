import ApertureGnomon101
import ApertureStencil101
/- No macroscopic set of children admits a joint finite-degree dual prediction of the dividing ratio. -/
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

def forecastable (V:Type) (R:K) (D Q k h:Nat) (δ:K) (N:Nat):Prop:=
  ∀ {A:Ultra} {I:Nat} {H:Signal K}
    {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
    {M:Nat→Quad V→K},
    Spray A R H D I t x y w X Y W → N<t.length → v.Sublist t →
    Pulses v w h k M →
    (∀e∈v,Normed k (fun i=>M i e) ∧ Box δ (stripe k (fun i=>M i e) (ratio dots x e))) →
    Q*v.length<t.length

theorem forecast (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0<R) (D Q k h:Nat) (d:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧ forecastable V R D Q k h δ N :=by
  have dq:=Nat.mul_pos d q
  obtain ⟨J,_,f⟩:=cg.diffuse bar cp (Day.cost (D*Q)) (k+1) (Day.cost_pos dq) (by omega)
  obtain ⟨η,u,z⟩:=f R rp
  obtain ⟨ε,p,g⟩:=scale_down (w:=(2:K)) (by grind) u
  obtain ⟨δ,b,l⟩:=sieve cp k (2*R) p
  obtain ⟨N,i⟩:=isolate (T:=R) cg cp 1 b J (D*Q) k h dq
  refine ⟨N^2,δ,b,?_⟩
  intro A I H t v x y w X Y W M s a r m o
  obtain ⟨S,α,β,Z,raw,den,sr,ox⟩:=s.peep p
  have low:N≤S.length:=by
    apply Nat.le_of_not_gt
    intro no
    have := Nat.pow_le_pow_left (Nat.le_of_lt no) 2
    have := Physical.sides raw.gr
    omega
  apply Nat.lt_of_not_ge
  intro bad
  have dd:S.length^2≤D*Q*v.length:=by
    rw [Nat.mul_assoc]
    exact Nat.le_trans den (Nat.mul_le_mul_left D bad)
  obtain ⟨U,F,f,_,sub,t',raw',j,c,close⟩:=i (raw.restrict r) (sr.sub r.subset) dd low
    m (fun e h=>(o e h).1.1)
  obtain ⟨L,k₁,sieve₁⟩:=l _ (o f (sub.subset t')).1
  apply avoid_cloud k₁ (List.length_pos_of_mem t')
    (z j (by rw [←Nat.pow_two];exact c) raw'.gr raw'.th raw'.sh raw'.gp raw'.bx)
  intro e b
  have e₀:=sub.subset b
  have e₁:=r.subset e₀
  obtain ⟨a,i,a'⟩:=sieve₁ _ _ (close e b) (ephemeris s e₁) (o e e₀).2
  exact ⟨a,i,by have:=ox e e₁;unfold Box at *;grind⟩

end
end Aperture101.Glint

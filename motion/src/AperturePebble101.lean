import ApertureRope101
/- A non-projective derivation has no individual algebraic first-velocity law, balanced or otherwise. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}
variable {f₁ f₂:ChartCoef K} {b':Bool} {A:Ultra} {D₀:Diff T}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem placed (o:Role):∃k,spinRole k .A=o:=by
  cases o
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem authentic (r:Raw σ E X Y W R) (b:Base T) (g:∀p∈σ,T (X p) ∧ T (Y p))
    (P:Diff T):phase E X (fun i=>P.fn (X i)) (fun i=>P.fn (Y i)) W
      (fun e=>P.fn (W e).1) (fun e=>P.fn (W e).2):=by
  intro e he i
  have c:=Parallel.chain r b g P e he i
  grind

theorem role (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B) (m:Nat) (o:Role):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K} {W:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T},
      N≤σ.length→Raw σ E X Y W R→Strong σ E J→Base T→(∀p∈σ,T (X p) ∧ T (Y p))→
      ¬display σ X Y (fun i=>D₀.fn (X i)) (fun i=>D₀.fn (Y i))→
      ∀f₁ f₂:ChartCoef K,Active m 3 f₁→Active m 3 f₂→
      B*count E (oneCut D₀ m o X Y f₁ f₂)<σ.length^2:=by
  obtain ⟨k,rfl⟩:=placed o
  obtain ⟨N,hN,h⟩:=fine_pair law cg bar cp rp jp bp k m
  obtain ⟨M,hM,w⟩:=single_role law cg bar cp R rp J B m (spinRole k .A)
  refine ⟨N+M,by omega,?_⟩
  intro σ E X Y W T D₀ n r j b g np f₁ f₂ u v
  by_cases a:balanced E X (fun i=>D₀.fn (X i))
  · have q:=authentic r b g D₀
    exact Nat.lt_of_not_ge (fun d=>np (h (by omega) r j q ((unroll_iff r q).mpr a) u v d))
  obtain ⟨p,t⟩:=Classical.not_forall.mp a
  obtain ⟨z,c⟩:=Classical.not_forall.mp t
  obtain ⟨e,ne⟩:=Classical.not_imp.mp c
  exact w (by omega) r j b g e ne f₁ f₂ u v

end Mast

end
end Aperture101.Motion

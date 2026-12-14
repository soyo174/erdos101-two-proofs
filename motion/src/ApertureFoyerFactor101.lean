import ApertureFoyerEcho101
/- Uniformly small diagonal scalar transport on one fixed unrolled pattern. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

theorem factor (cp:Supremum K) (q:Ridge.Hull.Chart s t X Y W) (p:Full t X Y W)
    (ep:0<ε):
    ∃δ:K,0<δ ∧ ∀{X' Y':V→K}{W':Quad V→K×K},
      Ridge.Hull.Chart s t X' Y' W'→Size s (move X Y X' Y') δ→
      Full t X' Y' W' ∧ depth s t X'=depth s t X ∧
      ∃J:V→K,Ridge.Hull.Cross s t X X' J ∧
        ∀i∈s,2*rad (1-J i)≤1 ∧ Box ε (1-J i):=by
  obtain ⟨θ,l,k⟩:=halve K
  obtain ⟨δ,u,v⟩:=Ridge.Hull.step cp q p l
  obtain ⟨a,j,w,b⟩:=small_fee ep
  have h:a≤1:=by grind
  have z:0<δ*a:=OrderedRing.mul_pos u j
  refine ⟨δ*a,z,?_⟩
  intro x y w' g y₀
  have r:Size s (move X Y x y) δ:=by
    intro i m
    have h₀:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤δ by grind)
    have:=y₀ i m
    unfold Box at *
    grind
  have g₁:=v x y w' g r
  obtain ⟨Z,h₁,d⟩:=solve cp q g.2.2 k l u g₁ (Ridge.Hull.moving q.2.2 g.2.2) z y₀
  have small:∀i∈s,2*rad (Z i)≤1 ∧ Box ε (Z i):=by
    intro i m
    have y₁:=Ridge.Hull.divide u (d i m)
    have:=Field.inv_mul_cancel (by grind:δ≠0)
    rw [show δ⁻¹*(δ*a*θ)=a*θ by grind only,←rad_box] at y₁
    rw [←rad_box]
    have ha:2*(a*θ)=a:=by grind only
    grind
  have half:=fun i m=>(small i m).1
  have f:=obtain_bases h₁ half
  have cr:=Ridge.Hull.cross f q.1 q.2.1 g.2.1
  refine ⟨?_,rank cr q.1 f.1,_,cr,?_⟩
  · suffices Repair s t X Y x y w' from this.1
    apply repair q g h₁ half
    intro r f
    obtain ⟨c,o,s₀⟩:=finite_size r s
    obtain ⟨j,v₀,_⟩:=solve cp q g.2.2 k l u g₁ f o s₀
    exact ⟨j,v₀⟩
  intro i m
  simp only [show 1-(1-Z i)=Z i by grind]
  exact small i m

end Foyer
end
end Aperture101.Motion

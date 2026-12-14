import ApertureFoyerImageRank101
/- Return frozen exact lifts to a genuine nearby gauge with a fixed checkpoint. No uniform modulus over varying patterns is needed. -/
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

theorem return_key (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (f:Full t X Y W)
    (v:∀j,Scalar t X (fun i=>M i j)) (h:∀i∈s,∀j,Box C (M i j))
    (g:∀w:Fin m→K,(∀i∈s,Box η (dot (M i) w))→∀j,Box 1 (w j))
    (l:0<C) (u:η'+η'=η) (eps:0<ε):
    ∃δ:K,0<δ ∧
      ∀{I:Type}{ρ:V→I}{X₁ Y₁ Y₀:I→K}{W₁ W₀:Quad I→K×K}{R d:K},
      Accurate s ρ→Gauge (s.map ρ) (t.map (rename ρ)) X₁ Y₀ W₀ R d Y₁ W₁→
      Size s (move X Y (X₁ ∘ ρ) (Y₁ ∘ ρ)) δ→
      Full (t.map (rename ρ)) X₁ Y₀ W₀ ∧
      depth (s.map ρ) (t.map (rename ρ)) X₁=depth s t X ∧
      ∃G:I→Fin m→K,(∀j,Scalar (t.map (rename ρ)) X₁ (fun i=>G i j)) ∧
        (∀i∈s.map ρ,∀j,Box (2*C) (G i j)) ∧
        (∀w:Fin m→K,(∀i∈s.map ρ,Box η' (dot (G i) w))→∀j,Box 1 (w j)) ∧
        (∀i∈s,∀j,Box ε (G (ρ i) j-M i j)):=by
  obtain ⟨γ,k,p⟩:=scale_down (show 0<2*C by grind) eps
  obtain ⟨δ,r,t₀⟩:=factor cp c f k
  refine ⟨δ,r,?_⟩
  intro I ρ X₁ Y₁ Y₀ W₁ W₀ R d a b e
  obtain ⟨p₀,q,J,U,D⟩:=t₀ (chart_pull c.1 b.raw) e
  obtain ⟨F,v₀,h₀,g₀,b₀⟩:=diagonal c.1 U D v h g u p
  have z:=fun j=>spread a (fun i=>F i j)
  let G:I→Fin m→K:=fun i j=>(z j).choose i
  have eq (i:V) (m:i∈s):G (ρ i)=F i:=funext (fun j=>(z j).choose_spec _ m)
  refine ⟨(gauge b).mpr (on_image c.1 a p₀),(image_equal a c.1).trans q,G,
    fun j=>push_scalar c.1 (v₀ j) (fun i k=>congrFun (eq i k) j),?_,?_,?_⟩
  · intro i k j
    obtain ⟨l,m,rfl⟩:=List.mem_map.mp k
    rw [eq l m]
    exact h₀ _ m j
  · intro w k
    apply g₀
    intro i l
    rw [←eq _ l]
    exact k _ (List.mem_map_of_mem l)
  intro i k j
  rw [eq i k]
  exact b₀ i k j

end Foyer
end
end Aperture101.Motion

import ApertureFoyerDrift101
/- The asymptotic independence of finitely many bounded columns is equivalent to a single positive checkpoint on an ultralarge set. -/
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

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

open Array101.Wave (Strong link singlemem budget count_sub)
open Array101.Hol (count select_in)
open Array101.Hol.Physical (sides)
open Array101
open CapVal101 (attends)
variable {d₁ b₁:Nat}

variable {zz:Nat→V→K} {aa:Nat→Fin m→K}

theorem Clean.bounded_check (h:Clean A ss MM) (cp:Supremum K)
    (f:∀j,∃C:K,0≤C ∧ A.p (fun n=>∀i∈ss n,Box C (MM n i j))):
    ∃η:K,0<η ∧ A.p (fun n=>Check (ss n) (MM n) η):=by
  apply Classical.byContradiction
  intro no
  have b (k:Nat): A.p (fun n=>∃a:Fin m→K,UnitVec a ∧
      ∀i∈ss n,Box (tiny K k) (dot (MM n i) a)):=by
    have r:¬A.p (fun n=>Check (ss n) (MM n) (tiny K k)):=
      fun g=>no ⟨_,tiny_pos K k,g⟩
    exact A.more ((A.side _).resolve_left r) (fun _ q=>unchecked q)
  obtain ⟨aa,v⟩:=Meridian.diagonal (fun _:Fin m=>(0:K))
    (fun n j a=>UnitVec a ∧ ∀i∈ss n,Box (tiny K j) (dot (MM n i) a)) b
  have u:A.p (fun n=>UnitVec (aa n)):=by
    apply A.more (v 0)
    rintro _ ⟨_,_,q,_⟩
    exact q
  obtain ⟨a,p,r⟩:=unit_limit u cp
  apply r
  apply h
  intro ε ep
  obtain ⟨δ,dp,_,g⟩:=small_fee ep
  obtain ⟨j,e⟩:=tiny_after cp dp
  apply A.more (A.both (v j) (dots_quiet (List.finRange m) f p _ dp))
  rintro n ⟨⟨k,ok,_,x⟩,z⟩ i l
  have q:=(x i l).widen (show tiny K k≤δ by have:=e k ok;grind)
  have y:=z i l
  unfold dot Box at q ⊢
  unfold Box at y
  grind only

theorem Clean.checkpoint (h:Clean A ss MM) (cp:Supremum K)
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j)):
    ∃η:K,0<η ∧ A.p (fun n=>∀a:Fin m→K,
      (∀i∈ss n,Box η (dot (MM n i) a))→∀j,Box 1 (a j)):=
  h.bounded_check cp (fun j=>(f j).1)

end Foyer
end
end Aperture101.Motion

import ApertureFoyerUnit101
/- Convergent coefficients can be replaced by their limits uniformly on bounded columns; the estimate is independent of the sampled label count. -/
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

theorem dots_quiet (l:List (Fin m))
    (f:∀j,∃C:K,0≤C ∧ A.p (fun n=>∀i∈ss n,Box C (MM n i j)))
    (v:∀j,Follows A (fun n=>aa n j) (a₁ j)) :
    Vanishes A ss (fun n i=>Variation.tot l (fun j=>MM n i j*a₁ j) -
      Variation.tot l (fun j=>MM n i j*aa n j)):=by
  induction l with
  | nil =>
    intro ε ep
    apply A.all
    intro n i _
    simp only [Variation.tot,List.map_nil,List.sum_nil]
    unfold Box
    grind
  | cons j l ih =>
    intro ε ep
    obtain ⟨C,cp,z⟩:=f j
    obtain ⟨d,dp,u⟩:=scale_down (show 0<C+1 by grind) ep
    apply A.more (A.both (A.both z (v j _ dp)) (ih _ dp))
    rintro n ⟨⟨b,y⟩,h⟩ i k
    have a:=(b i k).prod y
    have w:=h i k
    simp only [Variation.tot,List.map_cons,List.sum_cons] at w ⊢
    unfold Box at *
    grind only

theorem unit_limit (h:A.p (fun n=>UnitVec (aa n))) (cp:Supremum K):
    ∃a:Fin m→K,(∀j,Follows A (fun n=>aa n j) (a j)) ∧ ¬(∀j,a j=0):=by
  have b (j:Fin m):∃x:K,Follows A (fun n=>aa n j) x :=
    Germ.bounded cp (A.more h (fun _ q=>q.low j))
  obtain ⟨a,f⟩:=Classical.axiomOfChoice b
  refine ⟨a,f,?_⟩
  intro no
  obtain ⟨θ,tp,t⟩:=halve K
  obtain ⟨n,r,z⟩:=Ultra.exists_at (A.both h (A.every (List.finRange m)
    (fun n j=>Box θ (aa n j-a j)) (fun j _=>f _ _ tp)))
  obtain ⟨j,d⟩:=r.high
  have g:=z j (List.mem_finRange _)
  rw [no j] at g
  unfold Box at g
  unfold rad at d
  grind

end Foyer
end
end Aperture101.Motion

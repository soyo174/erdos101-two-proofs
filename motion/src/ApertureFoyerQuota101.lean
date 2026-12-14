import ApertureFoyerCompress101
import RippleBridge101
/- A density-only bound for the dimension of the bounded soft scalar space, uniform in the expansion parameter, ultrafilter, sampled tables and rank witnesses. -/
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

theorem quota (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K) (R:K) (D:Nat) (rp:1≤R) (dp:0<D):
    ∃B:Nat,0<B ∧ ∀H:Nat,0<H→∀{A:Ultra}{ss:Nat→List V}{tt:Nat→List (Quad V)}
      {XX YY:Nat→V→K}{WW:Nat→Quad V→K×K},
    (∀n₀:Nat,A.p (fun n=>n₀≤(ss n).length))→
    A.p (fun n=>Raw (ss n) (tt n) (XX n) (YY n) (WW n) R ∧
      Strong (ss n) (tt n) H ∧ (ss n).length^2≤D*(tt n).length)→
    ∀m:Nat,Thick A ss tt XX m→m<B:=by
  obtain ⟨B,h⟩:=Ripple.caps law cg bar cp R D rp dp
  refine ⟨B+1,by omega,?_⟩
  intro H hp A ss tt XX YY WW n₀ r m q
  obtain ⟨N,_,δ,d,_,pin⟩:=h H hp
  obtain ⟨MM,c,f⟩:=q
  obtain ⟨γ,g,y⟩:=c.checkpoint cp f
  obtain ⟨C,p,tg⟩:=scale_down d (show (0:K)<1 by grind)
  obtain ⟨θ,tp,eq⟩:=scale_down p g
  obtain ⟨ε,ep,tot⟩:=soft_total (V:=V) (List.finRange m) tp
  have u:=A.every (List.finRange m)
    (fun n j=>∃S,Soft (tt n) (XX n) (fun i=>MM n i j) S ε)
    (fun j _=>(f j).2 _ ep)
  obtain ⟨n,⟨⟨b,v⟩,z⟩,l⟩:=Ultra.exists_at (A.both (A.both (A.both (n₀ N) r) y) u)
  obtain ⟨F,_,short₀,t⟩:=pin b v.1 v.2.1 v.2.2
  have le:=pins_test (M:=MM n) t d p tg tp eq z
    (tot (M:=MM n) (fun j=>l j (List.mem_finRange _)))
  omega

end Foyer
end
end Aperture101.Motion

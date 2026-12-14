import ApertureFoyerGap101
/- Attach a separated bounded soft column as an extra coordinate. In the physical chart the distinguished first three coordinates may be left in place. -/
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

variable {NN:Nat→V→Fin k→K} {ZZ:Nat→V→Fin m→K} {dd:Nat→K}
open Burst.Meter (trio facade leadIn leadIn_eta facade_dot Checkpoint ballotBox tailBox)

variable {XX₀ YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}

variable {GG:Nat→V→Fin m→K}

theorem rotate_check (h:Checkpoint s (fun i=>put (Z i) (facade X Y M i)) γ):
    Checkpoint s (facade X Y (fun i=>put (Z i) (M i))) γ:=by
  intro a
  obtain ⟨p,r,rfl⟩:=leadIn_eta a
  obtain ⟨q,r,rfl⟩:=leadIn_eta r
  obtain ⟨u,r,rfl⟩:=leadIn_eta r
  obtain ⟨v,r,rfl⟩:=leadIn_eta r
  intro b
  have y:∀j,Box 1 (leadIn v (trio p q u r) j):=by
    apply h
    intro i k
    have w:=b i k
    dsimp only at w ⊢
    change Box γ (dot (leadIn _ _) _)
    rw [Burst.Meter.leadIn_dot,facade_dot]
    change Box γ (dot (facade _ _ _ _) (trio p q u (leadIn v r))) at w
    rw [facade_dot] at w
    change Box γ (_ + dot (leadIn _ _) (leadIn v r)) at w
    rw [Burst.Meter.leadIn_dot] at w
    unfold Box at w ⊢
    grind only
  simp only [trio,leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ] at y ⊢
  grind only

theorem attach_column (ep:0<η)
    (h:A.p (fun n=>Checkpoint (ss n) (MM n) η))
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j))
    (w:Faint A ss tt XX zz)
    (d:∃δ:K,0<δ ∧ A.p (fun n=>∀a:Fin m→K,¬∀i∈ss n,Box δ (zz n i-dot (MM n i) a))):
    Thick A ss tt XX (m+1) ∧
    ∃γ:K,0<γ ∧ A.p (fun n=>Checkpoint (ss n) (fun i=>put (zz n i) (MM n i)) γ):=by
  obtain ⟨δ,p,z⟩:=d
  obtain ⟨C,c,v⟩:=w.1
  obtain ⟨γ,q,r⟩:=gap_check (V:=V) (m:=m) p ep c
  have y:A.p (fun n=>Checkpoint (ss n) (fun i=>put (zz n i) (MM n i)) γ):=
    A.more (A.both h (A.both v z)) (fun _ j=>r j.1 j.2.1 j.2.2)
  refine ⟨⟨_,independent q y,?_⟩,γ,q,y⟩
  intro j
  cases j using Fin.cases with
  | zero=>simpa only [put,Fin.cases_zero] using w
  | succ j=>simpa only [put,Fin.cases_succ] using f j

theorem insert_extra (ep:0<η)
    (h:A.p (fun n=>Checkpoint (ss n) (facade (XX n) (YY n) (GG n)) η))
    (f:∀j,Faint A ss tt XX (fun n i=>facade (XX n) (YY n) (GG n) i j))
    (w:Faint A ss tt XX zz)
    (d:∃δ:K,0<δ ∧ A.p (fun n=>∀a:Fin (m+3)→K,¬∀i∈ss n,
      Box δ (zz n i-dot (facade (XX n) (YY n) (GG n) i) a))):
    Thick A ss tt XX (m+3+1) ∧
    ∃γ:K,0<γ ∧ A.p (fun n=>Checkpoint (ss n)
      (facade (XX n) (YY n) (fun i=>put (zz n i) (GG n i))) γ):=by
  obtain ⟨r,q,p,a⟩:=attach_column ep h f w d
  exact ⟨r,q,p,A.more a (fun _ b=>rotate_check b)⟩

end Foyer
end
end Aperture101.Motion

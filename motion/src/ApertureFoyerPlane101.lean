import ApertureFoyerExtend101
/- On a physical unit-diameter slice, the constant, abscissa and normalized ordinate always give three independent bounded soft columns. -/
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

theorem clean_plane (cp:Supremum K)
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n))) :
    Clean A ss (fun n i=>facade (XX n) (YY n) (fun _ (_:Fin 0)=>(0:K)) i):=by
  intro a
  obtain ⟨x,r,rfl⟩:=leadIn_eta a
  obtain ⟨y,r,rfl⟩:=leadIn_eta r
  obtain ⟨z,r,rfl⟩:=leadIn_eta r
  intro v
  have q (ε:K) (ep:0<ε):Box (3*(2*R+1)*ε) x ∧ Box (3*(2*R+1)*ε) y ∧
      Box (3*(2*R+1)*ε) z:=by
    obtain ⟨n,g,d⟩:=Ultra.exists_at (A.both u (v ε ep))
    rw [show 3*(2*R+1)*ε=ballotBox R ε by unfold ballotBox tailBox;grind only]
    apply g.basic
    intro i b
    have o:=d i b
    change Box ε (dot (facade _ _ _ _) (trio x y z r)) at o
    rw [facade_dot] at o
    have h:dot (fun _ :Fin 0=>(0:K)) r=0:=by simp [dot,Variation.tot]
    rw [h] at o
    unfold Box at *
    grind only
  have a:=vanish cp (fun ε ep=>(q ε ep).1)
  have b:=vanish cp (fun ε ep=>(q ε ep).2.1)
  have c:=vanish cp (fun ε ep=>(q ε ep).2.2)
  simp only [leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
  exact ⟨a,b,c,fun j=>Fin.elim0 j⟩

theorem faint_facade
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n)))
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j)) :
    ∀j,Faint A ss tt XX (fun n i=>facade (XX n) (YY n) (MM n) i j):=by
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨⟨1,by grind,A.all (fun _ _ _=>by unfold Box;grind)⟩,?_⟩,
    ⟨⟨rad R, Burst.mag_nonneg _,A.more u (fun n h i b=>
      (h.raw.bx i b).widen (by unfold rad;grind))⟩,?_⟩,
    ⟨⟨rad (R+1),Burst.mag_nonneg _,A.more u (fun n h i b=>
      (h.height i b).widen (by unfold rad;grind))⟩,?_⟩,f⟩
  · intro ε ep
    exact A.all (fun _=>⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩)
  · intro ε ep
    exact A.all (fun _=>⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩)
  intro ε ep
  apply A.more u
  intro n h
  refine ⟨WW n,?_⟩
  intro e me j
  dsimp only
  rw [h.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
  unfold Box
  grind only

theorem at_least_three (cp:Supremum K)
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n))) :
    Thick A ss tt XX 3:=
  ⟨_,clean_plane cp u,faint_facade (m:=0) u (fun j=>Fin.elim0 j)⟩

end Foyer
end
end Aperture101.Motion

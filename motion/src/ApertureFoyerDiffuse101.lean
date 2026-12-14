import ApertureFoyerShield101
/- Uniform linear anti-concentration for bounded soft frames on an ultralarge sequence. A single margin works for all unit covectors, even varying with the sample. -/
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

theorem Clean.diffuse (h:Clean A ss MM)
    (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K)
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j))
    (d B:Nat) (rp:1≤R) (dp:0<d) (bp:0<B)
    (size:∀L:Nat,A.p (fun n=>L≤(ss n).length))
    (good:A.p (fun n=>Raw (ss n) (tt n) (XX n) (YY n) (WW n) R ∧
      Strong (ss n) (tt n) d)):
    ∃γ:K,0<γ ∧ A.p (fun n=>∀a:Fin m→K,UnitVec a→
      B*count (ss n) (fun i=>Box γ (dot (MM n i) a))<(ss n).length):=by
  obtain ⟨η,p,c⟩:=h.checkpoint cp f
  obtain ⟨N,_,δ,dp',q⟩:=shield law cg bar cp R d B rp dp bp
  obtain ⟨θ,t,eq⟩:=scale_down (show (0:K)<2 by grind) p
  have g:=OrderedRing.mul_pos t dp'
  obtain ⟨ε,ep,r⟩:=soft_total (V:=V) (List.finRange m) g
  have u:=A.every (List.finRange m)
    (fun n j=>∃S,Soft (tt n) (XX n) (fun i=>MM n i j) S ε)
    (fun j _=>(f j).2 _ ep)
  refine ⟨θ*δ,g,?_⟩
  apply A.more (A.both (A.both (size N) good) (A.both c u))
  rintro n ⟨⟨l,b,s⟩,m₀,v⟩ a j
  obtain ⟨S,y⟩:=r (M:=MM n) (fun k=>v k (List.mem_finRange _))
      a (fun k=>(j.low k).widen (by grind))
  exact q θ t l b s y (test_large m₀ j (by grind only))

theorem Clean.avoid (h:Clean A ss MM)
    (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K)
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j))
    (d B:Nat) (rp:1≤R) (dp:0<d) (bp:0<B)
    (size:∀L:Nat,A.p (fun n=>L≤(ss n).length))
    (good:A.p (fun n=>Raw (ss n) (tt n) (XX n) (YY n) (WW n) R ∧
      Strong (ss n) (tt n) d)) (a:Fin m→K) (live:∃j,a j≠0):
    ∃γ:K,0<γ ∧ A.p (fun n=>
      B*count (ss n) (fun i=>Box γ (dot (MM n i) a))<(ss n).length):=by
  obtain ⟨j,l⟩:=live
  obtain ⟨w,p,_,u⟩:=scale_unit (a₁:=a) (C:=0) ⟨j,by unfold rad;grind⟩ (by grind)
  obtain ⟨ε,ep,g⟩:=h.diffuse law cg bar cp f d B rp dp bp size good
  obtain ⟨γ,gp,e⟩:=scale_down p ep
  refine ⟨γ,gp,A.more g ?_⟩
  intro n h
  apply Nat.lt_of_le_of_lt _ (h _ u)
  apply Nat.mul_le_mul_left
  apply Hol.count_mono
  intro i _ b
  rw [(dot_linear _).scale]
  have r:=b.prod (show Box w w by unfold Box;grind)
  rw [e,show dot (MM n i) a*w=w*dot (MM n i) a by grind only] at r
  exact r

end Foyer
end
end Aperture101.Motion

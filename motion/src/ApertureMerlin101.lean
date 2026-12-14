import ApertureWing101
/- A generic linear perturbation preserving all marked line directions, role separation and global no-five. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Array101.Wave (Strong)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {L:Nat→List K} {ν:Quad V→K} {e₀:Quad V} {p₀:V}

theorem choose_space (σ:List V) (U₁:V→K):
    ∃δ:K,0<δ ∧ ∀a:K,0<a→a<δ→∀i∈σ, Box 1 (a*U₁ i):=by
  induction σ with
  | nil=>exact ⟨1,OrderedRing.zero_lt_one,by simp⟩
  | cons i σ ih=>
    obtain ⟨d,p,q⟩:=ih
    have g:Box (Net.rad (U₁ i)) (U₁ i):=(Net.rad_box _ _).mp (Std.le_refl _)
    obtain ⟨c,v,j⟩:=scale_down (w:=Net.rad (U₁ i)+1) (by unfold Box at g;grind)
      OrderedRing.zero_lt_one
    obtain ⟨t,z,u,w⟩:=small p v
    refine ⟨t,z,?_⟩
    intro a l m k h
    rcases List.mem_cons.mp h with rfl|r
    · have lt:Box c a:=by unfold Box;grind
      exact (lt.prod (g.widen (show Net.rad (U₁ k)≤Net.rad (U₁ k)+1 by grind))).widen (Std.le_of_eq j)
    exact q a l (Std.lt_of_lt_of_le m u) k r

theorem arrange (cp:Supremum K) (σ:List V) (E:List (Quad V))
    (X Y U₁ U₂:V→K) (W:Quad V→K×K):
    ∃a:K,∃D:Pen K,Clock D a σ X U₁ ∧ Clock D a σ Y U₂ ∧
       (∀e∈E,D (W e).1=0) ∧ ∀i∈σ,Box 1 (a*U₁ i):=by
  obtain ⟨δ,d,f⟩:=choose_space σ U₁
  obtain ⟨a,p,q,D,t,z⟩:=clock cp d
    (σ.map X++σ.map U₁++σ.map Y++σ.map U₂++E.map (fun e=>(W e).1))
  refine ⟨a,D,⟨t,?_,?_⟩,⟨t,?_,?_⟩,?_,f a p q⟩
  all_goals intro i u; apply z; simp only [List.mem_append,List.mem_map];grind

def slide (a:K) (W:Quad V→K×K) (ν:Quad V→K) (e:Quad V):K×K :=
  ((W e).1,4*(W e).2+a*ν e)

def Redraw (E:List (Quad V)) (W:Quad V→K×K) (U₁ U₂:V→K) (ν:Quad V→K):Prop:=
  Array101.Wave.Lift E U₁ U₂ (fun e=>(W e).1) ν

theorem perturb (r:Raw σ E X Y W R) (g:Redraw E W U₁ U₂ ν)
    (p:Clock D a σ X U₁) (q:Clock D a σ Y U₂)
    (u:∀i∈σ,Box 1 (a*U₁ i)):
    Raw σ E (nudge a X U₁) (nudge a Y U₂) (slide a W ν) (4*R+1):=by
  have ch:=characteristic K
  have sh:Net.Shines E (nudge a X U₁) (nudge a Y U₂) (slide a W ν):=by
    intro e he i hi
    have s:=r.sh _ he i hi
    have t:=Array101.Wave.Lift.on g he (show attends e i from hi)
    unfold slide nudge
    dsimp
    rw [s,t];grind only
  have gap:Gap Net.dots E (nudge a X U₁):=by
    intro e he f hf
    obtain ⟨ea,eb,ec,_⟩:=r.gr.g.vertices e he
    obtain ⟨_,fb,fc,fd⟩:=r.gr.g.vertices f hf
    have z:=r.gp e he f hf
    have b:=u _ ea;have c:=u _ eb;have d:=u _ ec
    have k:=u _ fb;have l:=u _ fc;have m:=u _ fd
    simp only [Net.dots,nudge,Box] at z b c d k l m ⊢
    grind
  have ab (e:Quad V) (he:e∈E):nudge a X U₁ e.a≠nudge a X U₁ e.b:=by
    have z:nudge a X U₁ e.a+1≤nudge a X U₁ e.b:=(gap _ he _ he).1
    grind
  refine ⟨p.frame q ch r.gr sh ab,p.thin q ch r.th r.gr.nv,sh,gap,?_⟩
  intro i hi
  have t:=u _ hi
  have z:=r.bx _ hi
  unfold Box at *
  unfold nudge
  grind
end Parallel
end
end Aperture101.Motion

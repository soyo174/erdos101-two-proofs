import ApertureMerlin101
import ApertureRubric101
/- Stationary cross-ratio marks produce horizontal scalar lifts in the original physical table. -/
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

theorem diffRoles (r:Raw σ E X Y W R) (e:Quad V) (h:e∈E)
    (i j:Role) (q:i≠j):X (name i e)≠X (name j e):=by
  have p:=r.gp e h e h
  simp only [Net.dots] at p
  cases i <;> cases j <;> simp only [name] <;> grind

theorem unscale {x y u v s t:K}
    (g:x≠y) (p:u=s*(4*x+a*u)+t) (q:v=s*(4*y+a*v)+t)
    (r:z=s*(4*w+a*z)+t) :
    z=(u-v)*(x-y)⁻¹*w+(v-(u-v)*(x-y)⁻¹*y):=by
  have t₁:(u-v)*(w-y)=(z-v)*(x-y):=by
    have l:(u-v)*(1-s*a)=4*s*(x-y):=by grind only
    have m:(z-v)*(1-s*a)=4*s*(w-y):=by grind only
    have n:(1-s*a)*((u-v)*(w-y)-(z-v)*(x-y))=0:=by
      calc
        _=(u-v)*(1-s*a)*(w-y)-(z-v)*(1-s*a)*(x-y):=by grind only
        _=_:=by rw [l,m];grind only
    have nz:1-s*a≠0:=by
      intro h
      rw [h] at l
      have f:(4:K)≠0:=by grind
      grind
    grind only
  have f:=Field.mul_inv_cancel (show x-y≠0 by grind)
  calc
    _=(z-v)*((x-y)*(x-y)⁻¹)+v:=by rw [f];grind only
    _=((z-v)*(x-y))*(x-y)⁻¹+v:=by grind only
    _=_:=by rw [← t₁];grind only

def gradient (X U₁:V→K) (e:Quad V):K:=
  (U₁ e.a-U₁ e.b)*(X e.a-X e.b)⁻¹

def drift (X U₁:V→K) (e:Quad V):K:=
  U₁ e.b-gradient X U₁ e*X e.b

theorem scalar (r:Raw σ E X Y W R) {Y' U':V→K} {W':Quad V→K×K}
    (rh:Raw σ E (nudge a X U₁) (nudge a Y' U') W' (4*R+1))
    (p:Clock D a σ X U₁) :
    Array101.Wave.Lift (Net.part E (fun e=>¬Pendulum.moving D (nudge a X U₁) e)) X U₁
      (gradient X U₁) (drift X U₁):=by
  intro e h i
  obtain ⟨he,v⟩:=Net.mem.mp h
  have r₁ (i:Role):D (D (nudge a X U₁ (name i e)))=0:=by
    have z:=designate r.gr i _ he
    rw [p.move z,p.right _ z]
  have r₂:D (Pendulum.cross (fun i=>nudge a X U₁ (name i e)))=0:=Classical.byContradiction v
  obtain ⟨s,t,u⟩:=affine_rates (Z:=fun i=>nudge a X U₁ (name i e))
    (characteristic K) (diffRoles rh e he) r₁ r₂
  have r₃ (j:Role):U₁ (name j e)=s*(4*X (name j e)+a*U₁ (name j e))+t:=by
    have w:=u j
    rw [p.move (designate r.gr j _ he)] at w
    exact w
  exact unscale (diffRoles r e he .A .B (by intro k;cases k)) (r₃ .A) (r₃ .B) (r₃ i)

theorem bundle (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ν:Quad V→K},N≤σ.length→Raw σ E X Y W R→
      σ.length^2≤d*E.length→Redraw E W U₁ U₂ ν→
      ∃u,u.Sublist σ ∧ ∃F,F.Sublist E ∧ Raw u F X Y W R ∧
      σ.length≤2*(2*d)*u.length ∧ u.length^2≤2*(2*d)*F.length ∧ Strong u F (2*d) ∧
      Array101.Wave.Lift F X U₁ (gradient X U₁) (drift X U₁):=by
  obtain ⟨N,np,f⟩:=stills law cg bar cp (4*R+1) (2*d)
  refine ⟨N,np,?_⟩
  intro σ E X Y U₁ U₂ W ν n r d' g
  obtain ⟨a,D,p,q,dirs,b⟩:=arrange cp σ E X Y U₁ U₂ W
  have rh:=perturb r g p q b
  have c:=keep d' (f n rh D dirs)
  have k:=scalar r rh p
  obtain ⟨u,us,F,v,z,w,h,t⟩:=Array101.Wave.strong (r.restrict List.filter_sublist)
    (Nat.lt_of_lt_of_le np n) c
  exact ⟨u,us,F,v.trans List.filter_sublist,z,w,h,t,fun e l=>k e (v.subset l)⟩
end Parallel
end
end Aperture101.Motion

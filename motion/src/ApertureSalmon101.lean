import ApertureWeir101
/- Polarization converts the three stacked slope identity into one common scale. -/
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

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

def tri (a b c:K) (i:Fin 3):K:=if i=0 then a else if i=1 then b else c
def row (Y U₁ U₂:V→K) (i:V):Fin 3→K:=tri (Y i) (U₁ i) (U₂ i)
def axis (W:Quad V→K×K) (A:Quad V→K) (e:Quad V):Fin 3→K:=
  tri (W e).1 (A e) ((W e).1*A e)
def foot (W:Quad V→K×K) (B ν:Quad V→K) (e:Quad V):Fin 3→K:=
  tri (W e).2 (B e) ((W e).1*B e + ν e)
def relation (z:Register (Fin 3)→K):K:=
  z (.inl (2,true))-z (.inl (0,true))*z (.inl (1,true))

theorem degree:Tint 2 (relation (K:=K)) :=
  ((Tint.coord _).raise (by decide : 1≤2)).sub ((Tint.coord _).mul (Tint.coord _))

theorem paid {A B:Quad V→K} (k:Nat):count E
    (fun e=>relation (audit k X (axis W A) (foot W B ν) e)=0)=E.length:=by
  unfold count
  rw [List.filter_eq_self.mpr]
  intro e _
  apply _root_.decide_eq_true
  change (W e).1*A e-(W e).1*A e=0
  grind

variable {Z:V→Fin 3→K} {A B:Quad V→K} {C T:Quad V→Fin 3→K}

theorem polar (ch:Unramified K) {e f:Quad V}
    (h:relation (rack3 (fun i=>axis W A e i+2*(axis W A f i-axis W A e i)) (T e) 0 0 0)=0):
    ((W e).1-(W f).1)*(A e-A f)=0:=by
  change (W e).1*A e+2*((W f).1*A f-(W e).1*A e)-
    ((W e).1+2*((W f).1-(W e).1))*(A e+2*(A f-A e))=0 at h
  have t:(2:K)≠0:=by have t:=ch 2 (by decide);rwa [←Semiring.ofNat_eq_natCast] at t
  grind

theorem blend {u v:Fin 3→K} (p:affineRows X σ Z 1 0 u) (q:affineRows X σ Z 1 0 v):
    affineRows X σ Z 1 0 (fun i=>u i+2*(v i-u i)):=by
  intro f t c d h
  rw [t,minus_linear t,p _ t _ _ h,q _ t _ _ h]
  grind

variable [LE K]

theorem column (r:Raw σ E X Y W R) (h:Lift E X U₁ A B) (g:Redraw E W U₁ U₂ ν):
    stacked E X (row Y U₁ U₂) (axis W A) (foot W B ν):=by
  intro i e he t
  by_cases a:i=0
  · simp only [row,tri,a,if_true,axis,foot];exact r.sh e he _ (chosen t e)
  by_cases b:i=1
  · simp only [row,tri,if_neg a,if_pos b,axis,foot];exact h e he t
  simp only [row,tri,if_neg a,if_neg b,axis,foot]
  have v:=g e he t
  rw [v,h e he t];grind

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem envelope (r:Raw σ E X Y W R) (l:stacked E X Z C T) (e:Quad V) (he:e∈E):
    affineRows X σ Z 1 0 (C e) ∧ affineRows X σ Z 0 1 (T e):=by
  have x (f:(Fin 3→K)→K) (lf:Linear f) (c d:K)
      (v:∀i∈σ,f (Z i)=c*X i+d):f (C e)=c ∧ f (T e)=d:=by
    apply dual_single r he
    intro o
    have a:=v _ (designate r.gr o e he)
    have t:Z (name o e)=(fun i=>T e i+X (name o e)*C e i):=by
      funext i
      have t₁:Z (name o e) i=C e i*X (name o e)+T e i:=l i e he o
      rw [t₁];grind
    rw [t,lf] at a
    grind
  constructor
  · intro f lf c d v
    rw [(x f lf c d v).1];grind
  intro f lf c d v
  rw [(x f lf c d v).2];grind

theorem forced (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) {d:Nat} (dp:0<d):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ν A B:Quad V→K},N≤σ.length→Raw σ E X Y W R→
      Strong σ E J→σ.length^2≤d*E.length→2≤E.length→Redraw E W U₁ U₂ ν→
      Lift E X U₁ A B→∃a:K,∀e∈E,A e=a:=by
  obtain ⟨N,np,u⟩:=blanket law cg bar cp rp jp dp 0 2
  refine ⟨N,np,?_⟩
  intro σ E X Y U₁ U₂ W ν A B n r j den large g h
  apply common_rate j r large
  intro e he f hf
  have z:=column r h g
  have w:=envelope r z e he
  have t:=envelope r z f hf
  apply polar (T:=foot W B ν) (characteristic K)
  exact u n r j z degree (by rw [paid];exact den) _ _ (blend w.1 t.1) w.2 0 0 0
end Parallel
end
end Aperture101.Motion

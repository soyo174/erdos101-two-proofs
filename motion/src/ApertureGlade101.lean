import ApertureDappled101
/- Untwisting the scalar gauge gives exactly a lift to homogeneous coordinates. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (combine combine_apply upper sealedLinear steadied gain drop renew)
open Array101.Abel (box mem_box)

namespace Weft
variable {A₀:Plan K} {w₁:Index q₀→K}

def stroke (f:Rail K→K) (A:List (Rail K)) (l:List K):K:=
  match A,l with
  | p::a,t::l=>f p*t+stroke f a l
  | _,_=>0

section pure
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem direct (f:Rail K→K) (A:List (Rail K)) (B:List (K×K)) (x:K):
    stroke f A (aug B x)=stroke f A (B.map Prod.fst)*x+stroke f A (B.map Prod.snd):=by
  induction A generalizing B with
  | nil=>simp only [stroke];grind
  | cons p A ih=>
    cases B with
    | nil=>simp only [aug,List.map_nil,stroke];grind
    | cons q B=>
      have u:=ih B
      simp only [aug,List.map_cons,stroke] at u ⊢;grind

def scaleR (p:Rail K):K:=p.2.2

theorem layout (A:List (Rail K)) (l:List K) (o:Bool) (x:K):
    Atrium.draw A l o x=stroke (fun p=>rail p o) A l+x*stroke scaleR A l:=by
  induction A generalizing l with
  | nil=>simp only [stroke,Atrium.draw];grind
  | cons p A ih=>
    cases l with
    | nil=>simp only [stroke,Atrium.draw];grind
    | cons q l=>
      have u:=ih l
      simp only [stroke,Atrium.draw,plumb,scaleR];grind

theorem line (pg:Pages t X Z₀ C₀) (A:List (Rail K)) (f:Rail K→K)
    (v:e₁∈t) (i:Role):
    stroke f A (Z₀ (name i e₁))=stroke f A ((C₀ e₁).map Prod.fst)*X (name i e₁)+
      stroke f A ((C₀ e₁).map Prod.snd):=by
  rw [pg _ v i,direct]

theorem unshear (cp:c≠0) (h:Motion.unrolled t X (shear X Y a b c) U₀ (Ridge.tip U₀ V₀ a c)):
    Motion.unrolled t X Y U₀ V₀:=by
  obtain ⟨z,u,v,w⟩:=h
  refine ⟨z,u,v,?_⟩
  obtain ⟨P,Q,g⟩:=u
  obtain ⟨L,M,j⟩:=v
  obtain ⟨H,I,d⟩:=w
  refine grant ?_
  intro e he
  refine ⟨c⁻¹*H e+a*L e-b*P e,c⁻¹*I e+a*M e-b*Q e,?_⟩
  intro i
  have u:=g _ he i
  have v:=j _ he i
  have w:=d _ he i
  simp only [shear,Ridge.tip] at w
  have k:=Field.inv_mul_cancel cp
  have eq:=congrArg (fun x=>c⁻¹*x) w
  dsimp only at *
  grind only
end pure

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem to_unrolled (r:Raw s t X Y W R) (pg:Pages t X Z₀ C₀)
    (h:Ambient s X Y U₀ V₀ Z₀):
    Motion.unrolled t X Y U₀ V₀:=by
  obtain ⟨⟨M,A⟩,b⟩:=h
  let z:=fun i=>M.i*X i+M.j*Y i+stroke scaleR A (Z₀ i)
  refine ⟨z,grant ?_,grant ?_,grant ?_⟩
  · intro e u
    refine ⟨M.i+M.j*(W e).1+stroke scaleR A ((C₀ e).map Prod.fst),
      M.j*(W e).2+stroke scaleR A ((C₀ e).map Prod.snd),?_⟩
    intro i
    dsimp only [z]
    rw [r.sh _ u _ (chosen i e),line pg A scaleR u];grind
  · intro e u
    let f:=fun p:Rail K=>rail p false
    refine ⟨M.a+M.b*(W e).1+stroke f A ((C₀ e).map Prod.fst),
      M.p+M.b*(W e).2+stroke f A ((C₀ e).map Prod.snd),?_⟩
    intro i
    have w:=(b _ (designate r.gr i e u)).1
    dsimp only at w
    dsimp only [z]
    rw [w,layout,line pg A f u,r.sh _ u _ (chosen i e)]
    unfold Motor.X Array101.Pearl.xfield
    grind
  intro e u
  let f:=fun p:Rail K=>rail p true
  refine ⟨M.c+M.d*(W e).1+stroke f A ((C₀ e).map Prod.fst),
    M.q+M.d*(W e).2+stroke f A ((C₀ e).map Prod.snd),?_⟩
  intro i
  have w:=(b _ (designate r.gr i e u)).2
  dsimp only at w
  dsimp only [z]
  rw [w,layout,line pg A f u,r.sh _ u _ (chosen i e)]
  unfold Motor.Y Array101.Pearl.yfield
  grind

end Weft
end Ridge
end
end Aperture101.Motion

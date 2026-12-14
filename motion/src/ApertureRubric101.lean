import ApertureTinman101
/- A single seven-variable test forbids movable cross-ratios with frozen directions. -/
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

def headTest (K:Type) [Field K] (j:ExpKey):K :=
  if j=[1,0,0,0,0,0,0] then 1 else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_head {f:ChartCoef K} (l:List K) (a:K) :
    script 2 f (a::l)=script 2 (fun j=>f (0::j)) l+script 2 (fun j=>f (1::j)) l*a:=by
  rw [script]
  simp only [stripe]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem head_valid {z:K} (a:z=0) (l:List K) (s:l.length=6):
    Valid 2 (headTest K) (z::l):=by
  constructor
  · rw [List.length_cons,s]
    exact ⟨[1,0,0,0,0,0,0],by decide,by simp [headTest];grind⟩
  rw [linear_head,a]
  have t:script 2 (fun j=>headTest K (0::j)) l=0:=by
    apply script_zero
    intro i _
    simp [headTest]
  rw [t];grind

theorem stills (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (B:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
      N≤σ.length→Raw σ E X Y W R→∀D:Pen K,(∀e∈E,D (W e).1=0)→
      B*count E (Pendulum.moving D X)<σ.length^2:=by
  obtain ⟨N,p,g⟩:=Pendulum.finite_seven law cg bar cp R B 2
  refine ⟨N,p,?_⟩
  intro σ E X Y W n r D h
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B (count_mono E ?_)) (g n r D (headTest K))
  exact fun e u j=>⟨j,head_valid (h e u) (D (W e).2::row5 0 X W e) rfl⟩

theorem complement (E:List (Quad V)) (P:Quad V→Prop):
    E.length=count E P+(Net.part E (fun e=>¬P e)).length:=by
  induction E with
  | nil=>rfl
  | cons a E ih=>
    simp only [count,Net.part,List.filter_cons] at ih ⊢
    by_cases g:P a <;> simp [g] at ih ⊢ <;> omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem keep {d:Nat} (s:σ.length^2≤d*E.length)
    (h:2*d*count E (Pendulum.moving D X)<σ.length^2):
    σ.length^2≤2*d*(Net.part E (fun e=>¬Pendulum.moving D X e)).length:=by
  rw [complement E (Pendulum.moving D X),Nat.mul_add] at s
  rw [Nat.mul_assoc] at h ⊢
  omega
end Parallel
end
end Aperture101.Motion

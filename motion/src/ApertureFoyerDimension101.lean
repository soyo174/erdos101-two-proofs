import ApertureFoyerProjection101
/- Soft rank defined by ordinary finite families modulo uniform null sequences. No varying-indices ultraproduct or Hahn–Banach assumption is used. -/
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

def Vanishes (A:Ultra) (ss:Nat→List V) (zz:Nat→V→K):Prop:=
  ∀δ:K,0<δ→A.p (fun n=>∀i∈ss n,Box δ (zz n i))

def Clean (A:Ultra) (ss:Nat→List V) (MM:Nat→V→Fin m→K):Prop:=
  ∀a:Fin m→K,Vanishes A ss (fun n i=>dot (MM n i) a)→∀i,a i=0

def Thick (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V)) (XX:Nat→V→K)
    (m:Nat):Prop:=
  ∃MM:Nat→V→Fin m→K,Clean A ss MM ∧ ∀j,Faint A ss tt XX (fun n i=>MM n i j)

def Frame (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V)) (XX:Nat→V→K)
    (MM:Nat→V→Fin m→K):Prop:=
  ∀f,Faint A ss tt XX f→∃a:Fin m→K,Vanishes A ss (fun n i=>f n i-dot (MM n i) a)

def put (x:K) (a:Fin m→K):Fin (m+1)→K:=Fin.cases (motive:=fun _=>K) x a

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_put (x:K) (a:Fin m→K) (b:Fin (m+1)→K):
    dot (put x a) b=x*b 0+dot a (fun j=>b j.succ):=by
  unfold dot Variation.tot
  rw [List.finRange_succ]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,put,
    Fin.cases_zero,Fin.cases_succ]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Clean.tail (h:Clean A ss MM)
    (v:Vanishes A ss (fun n i=>dot (put (rr n i) (MM n i)) a₂))
    (g:¬∀j,a₂ j=0):a₂ 0≠0:=by
  intro z
  have q:∀j:Fin m,a₂ j.succ=0:=by
    apply h (fun j=>a₂ j.succ)
    intro δ p
    apply A.more (v _ p)
    intro n d i m
    have y:=d i m
    dsimp only at y
    rw [dot_put,z,Semiring.mul_zero,show ∀v:K,0+v=v by intro v;grind] at y
    exact y
  exact g (Fin.cases z q)

theorem lower (h:Clean A ss MM)
    (f:∀j,Faint A ss tt XX (fun n i=>MM n i j))
    (b:¬Thick A ss tt XX (m+1)):Frame A ss tt XX MM:=by
  intro z p
  let L:=fun n i=>put (z n i) (MM n i)
  have n:¬Clean A ss L:=by
    intro w
    apply b
    refine ⟨L,w,?_⟩
    intro j
    cases j using Fin.cases with
    | zero=>simpa only [L,put,Fin.cases_zero] using p
    | succ j=>simpa only [L,put,Fin.cases_succ] using f j
  obtain ⟨a,m⟩:=Classical.not_forall.mp n
  have u:Vanishes A ss (fun n i=>dot (L n i) a):=
    Classical.byContradiction (fun g=>m (fun e=>(g e).elim))
  have w:=h.tail (rr:=z) u (fun r=>m (fun _=>r))
  refine ⟨fun j=> -(a 0)⁻¹*a j.succ,?_⟩
  intro δ dp
  obtain ⟨ε,ep,d⟩:=scale_down (show 0<rad ((a 0)⁻¹)+1 by have:=Burst.mag_nonneg ((a 0)⁻¹);grind) dp
  apply A.more (u _ ep)
  intro n g i p
  have l:=g i p
  dsimp only [L] at l ⊢
  rw [dot_put] at l
  have c:Box (rad ((a 0)⁻¹)+1) ((a 0)⁻¹):=by rw [←Net.rad_box];grind
  have e:=l.prod c
  rw [d] at e
  rw [(dot_linear (MM n i)).scale (fun j=>a j.succ) _]
  have:=Field.mul_inv_cancel w
  have k:z n i- -(a 0)⁻¹*dot (MM n i) (fun j=>a j.succ)=
      (z n i*a 0+dot (MM n i) (fun j=>a j.succ))*(a 0)⁻¹:=by grind only
  rw [k]
  exact e

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Frame.spans (f:Frame A ss tt XX MM):Spans A ss tt XX MM:=by
  intro z h δ p
  obtain ⟨a,j⟩:=f _ h
  exact A.more (j _ p) (fun _ v=>⟨a,v⟩)

end Foyer
end
end Aperture101.Motion

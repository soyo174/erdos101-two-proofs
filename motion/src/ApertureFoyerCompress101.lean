import ApertureFoyerCheckpoint101
/- Soft interpolation for bounded coefficient combinations, followed by finite coordinate pinning. The accuracy requirement may depend on m, the checkpoint and the pin threshold. -/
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

theorem soft_total (l:List (Fin m)) (p:0<θ) :
    ∃ε:K,0<ε ∧ ∀{t:List (Quad V)}{X:V→K}{M:V→Fin m→K},
      (∀j,∃S,Soft t X (fun i=>M i j) S ε)→
      ∀a:Fin m→K,(∀j,Box 2 (a j))→
      ∃S,Soft t X (fun i=>Variation.tot l (fun j=>M i j*a j)) S θ:=by
  induction l generalizing θ with
  | nil =>
    refine ⟨1,by grind,?_⟩
    intro t X M f a b
    refine ⟨fun _=>(0,0),?_⟩
    intro e _ i
    simp only [Variation.tot,List.map_nil,List.sum_nil]
    unfold Box
    grind
  | cons j l ih =>
    obtain ⟨d,dp,_,k⟩:=small_fee p
    obtain ⟨q,qp,eq⟩:=scale_down (show (0:K)<2 by grind) dp
    obtain ⟨w,wp,b⟩:=ih dp
    have small:∃ε:K,0<ε ∧ ε≤q ∧ ε≤w:=by
      by_cases z:q≤w
      · exact ⟨q,qp,by grind,z⟩
      · exact ⟨w,wp,by grind,by grind⟩
    obtain ⟨ε,ep,eq₁,ew⟩:=small
    refine ⟨ε,ep,?_⟩
    intro t X M f a h
    have fs (j:Fin m):∃S,Soft t X (fun i=>M i j) S w:=by
      obtain ⟨S,z⟩:=f j
      exact ⟨S,z.widen ew⟩
    obtain ⟨U,y⟩:=b fs a h
    obtain ⟨T,r⟩:=f j
    refine ⟨fun e=>((T e).1*a j+(U e).1,(T e).2*a j+(U e).2),?_⟩
    intro e m i
    have u:=((r.widen eq₁) e m i).prod (h j)
    have v:=y e m i
    simp only [Variation.tot,List.map_cons,List.sum_cons] at v ⊢
    unfold Box at u v ⊢
    grind only

theorem pins_test (h:Ripple.Pins s t X F δ) (dp:0<δ)
    (cp:0<C) (tg:C*δ=1) (tp:0<θ) (eq:θ*C=γ)
    (test:Check s M γ) (f:
      ∀a:Fin m→K,(∀j,Box 2 (a j))→∃S,Soft t X (fun i=>dot (M i) a) S θ):
    m≤F.length:=by
  have q:Space (fun _ :V→K=>True):=⟨fun _ _=>trivial,fun _ _ _=>trivial⟩
  have z:Enough F (fun _ :V→K=>True) m:=by
    apply Enough.family (M:=M) q trivial (fun _=>trivial)
    intro a g i
    apply Classical.byContradiction
    intro no
    have ap:0<rad (a i):=by unfold rad;grind
    obtain ⟨w,_,_,u⟩:=scale_unit (a₁:=a) (C:=0) ⟨i,ap⟩ (by grind)
    let b:=fun j=>2*(w*a j)
    have low (j:Fin m):Box 2 (b j):=by
      have y:=u.low j
      unfold b Box at *
      grind only
    obtain ⟨S,v⟩:=f b low
    have base:∀j∈F,Box θ (dot (M j) b):=by
      intro j jm
      unfold b
      rw [(dot_linear _).scale,(dot_linear _).scale,g j jm]
      unfold Box
      grind
    have c:=h.control (by grind) tg cp v (by grind) base
    rw [show C*θ=γ by grind] at c
    obtain ⟨j,hj⟩:=u.high
    have qj:=test b c j
    unfold b Box at qj
    unfold rad at hj
    grind
  exact z F (fun _ _ r=>r)

end Foyer
end
end Aperture101.Motion

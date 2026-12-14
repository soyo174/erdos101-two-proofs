import ApertureArrows101
/- One seven-variable relation, arbitrary compatible velocities: no derivation, normalization, moving cross ratio or second relation required. -/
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


def Deflect (V:Type) (R:K) (J D k m:Nat):Prop:=
  ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K},
    N≤s.length→Raw s t X Y W R→Strong s t J→compatible t X U V₀ W W₀→
    ¬Mast.display s X Y U V₀→∀F:ChartCoef K,(∃i∈ilist m 7,F i≠0)→
    D*count t (fun e=>script m F (tuple k X W W₀ e)=0)<s.length^2

theorem deflect (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (k m:Nat):Deflect V R J D k m:=by
  obtain ⟨H,ε,ep,N,np,b⟩:=Array101.Reed.normalize law cg bar cp R J rp jp
  have r:Tests V K:=⟨law,cg,bar,cp⟩
  have rp':1≤Array101.Reed.room R 1:=by unfold Array101.Reed.room;grind
  obtain ⟨L,lp,d⟩:=high_cut r rp' jp dp ep H k (degree m)
  refine ⟨N+L+D,by omega,?_⟩
  intro s t X Y U V₀ W W₀ w gr g h no F active
  let E:=Net.part t (fun e=>script m F (tuple k X W W₀ e)=0)
  have sub:E.Sublist t:=List.filter_sublist
  apply Nat.lt_of_not_ge
  intro p
  change s.length^2≤D*E.length at p
  have nt:2≤t.length:=by
    by_cases le:E.length≤1
    · have a:=Nat.mul_le_mul_left D le
      have z:=Nat.le_self_pow (n:=2) (by decide) s.length
      omega
    have:=sub.length_le
    omega
  obtain ⟨a,b₁,c,z,raw,hgt⟩:=Array101.Reed.uplift gr nt
  have c₁:=compatible_change a b₁ c h
  have bad:¬Mast.display s X (shear X Y a b₁ c) U (tip U V₀ a c):=
    fun t=>no (return_display z t)
  obtain ⟨M,α,u,small,dist⟩:=b (by omega : N≤s.length) raw g hgt c₁ bad
  have shift:=Array101.Reed.shift raw c₁ M α
  have arm:=Array101.Reed.arm raw hgt shift rp (show (1:K)≤1 by grind) (fun i j=>small i j)
  obtain ⟨G,ac,eq⟩:=adjust a b₁ M z u active
  apply d (by omega : L≤s.length) sub p arm.raw g arm.ori arm.pass small arm.cap arm.vel dist G ac
  intro e j
  have m₀:=(Net.mem.mp j).2
  exact (suited a b₁ c α M k (degree m) G X W W₀ e).trans
    ((eq _ _ _ _ _ _ _).trans m₀)

end Ridge
end
end Aperture101.Motion

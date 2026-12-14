import ApertureRolling101
import AbelConcentrate101
/- Apply the same bounded approximate abelian collapse in any cyclic role order. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}

variable {δ:K} {Q m:Nat}



open Array101.Abel
def Rolled (V K:Type) [Field K] [LE K] (D A k J P:Nat) (L:Nat→Nat) (M:Nat) :=
  ∀{s:List V} {W:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
    J≤s.length → s.length*s.length≤D*W.length →
    FrameGraph s W (point x y)→ThinLines s (point x y)→
    Shines W x y Z→Gap dots W x→ (∀i∈s,Box (A:K) (x i)) →
    ∃S:List (Quad V),S.Sublist W ∧ s.length^2 ≤ P*S.length ∧
      ∀e∈S,∀f∈S,Chase.Close (W.map (roll k)) L M (roll k e) (roll k f)

theorem coil (law:NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (D A k:Nat) (hd:0<D) (ha:0<A) :
    ∃J P:Nat,0<J ∧ 0<P ∧ ∀L:Nat→Nat,∃M:Nat,Rolled V K D A k J P L M := by
  obtain ⟨J,P,p,q,h⟩:=Chase.concentrate law bar cp D (rotateBound A k) hd (rotateBound_pos ha k)
  have j:=Nat.mul_pos hd p
  refine ⟨D*J,D*P,j,Nat.mul_pos hd q,?_⟩
  intro L
  obtain ⟨M,t⟩:=h L
  refine ⟨M,?_⟩
  intro s W x y Z n d g b s₀ h₀ v
  obtain ⟨s',_,r,w,e,_,_,_,u⟩:=rolled ha k (Nat.lt_of_lt_of_le j n) d g b s₀ h₀ v
  obtain ⟨T,l,a,c⟩:=t (Nat.le_of_mul_le_mul_left (Nat.le_trans n r) hd) e
    u.graph u.thin u.shines u.gap u.box
  obtain ⟨S,z,rfl⟩:=List.sublist_map_iff.mp l
  refine ⟨S,z,?_,fun _ k _ q=>c _ (List.mem_map_of_mem k) _ (List.mem_map_of_mem q)⟩
  rw [Nat.pow_two,List.length_map] at a
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans w (Nat.mul_le_mul_left D a)
end
end Aperture101.Meridian

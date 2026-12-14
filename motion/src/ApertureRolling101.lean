import ApertureWheel101
/- Cyclic rotation with an integer box cap, and no loss on occupied vertices. -/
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



def rotateBound (A:Nat) : Nat→Nat
| 0=>A
| k+1=>let b:=rotateBound A k; (4*b)*(4*b)

theorem rotateBound_pos {A:Nat} (h:0<A) (k:Nat) : 0<rotateBound A k := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact Nat.mul_pos (by omega) (by omega)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rot_cast {A:Nat} : (↑(rotateBound A (k+1)):K)=rr (↑(rotateBound A k):K) := by
  have four: (↑(4:Nat):K)=4:=by
    change (↑(3+1:Nat):K)=4
    rw [Semiring.natCast_succ]
    change (↑(2+1:Nat):K)+1=4
    rw [Semiring.natCast_succ]
    change (↑(1+1:Nat):K)+1+1=4
    rw [Semiring.natCast_succ,Semiring.natCast_one];grind
  simp only [rotateBound,rr,Semiring.natCast_mul,four]

theorem one_cap {A:Nat} (h:0<A) : (1:K)≤(A:K) := by
  have p:1≤A:=h
  induction p with
  | refl=>rw [Semiring.natCast_one];grind
  | step _ _=>rw [Semiring.natCast_succ];grind

theorem Well.rolls {A:Nat} (h:Well s W x y Z (A:K)) (a:0<A) (nz:W≠[]) (k:Nat) :
    ∃u v:V→K,∃z:Quad V→K×K,Well s (W.map (roll k)) u v z (↑(rotateBound A k):K) := by
  induction k with
  | zero=>
    have z:roll 0 (V:=V)=id:=rfl
    rw [z,List.map_id]
    exact ⟨_,_,_,h⟩
  | succ k ih=>
    obtain ⟨u,v,z,g⟩:=ih
    obtain ⟨d,p⟩:=g.north (fun m=>nz (List.map_eq_nil_iff.mp m))
    have turn (j:Nat) (e:Quad V) : next (roll j e)=roll (j+1) e:=by
      induction j generalizing e with
      | zero=>rfl
      | succ j q=>exact q (next e)
    have c:=g.rotates (one_cap (rotateBound_pos a k)) p
    rw [List.map_map,show (@next V) ∘ (roll k)=roll (k+1) by funext;exact turn k _] at c
    rw [rot_cast]
    exact ⟨_,_,_,c⟩

theorem rolled {A:Nat} (a:0<A) (k:Nat) (sp:0<s.length) (den:s.length*s.length≤D*W.length)
    (gr:FrameGraph s W (point x y)) (th:ThinLines s (point x y))
    (sh:Shines W x y Z) (gp:Gap dots W x) (bx:∀i∈s,Box (A:K) (x i)) :
    ∃s':List V,s'.Sublist s ∧ s.length≤D*s'.length ∧
      s.length*s.length≤D*(s'.length*s'.length) ∧ s'.length*s'.length≤D*(W.map (roll k)).length ∧
      ∃u v:V→K,∃z:Quad V→K×K,Well s' (W.map (roll k)) u v z (↑(rotateBound A k):K) := by
  obtain ⟨s',l,b,h⟩:=seats gr th sh gp bx
  have ss:=Nat.mul_pos sp sp
  have pos:W≠[]:=by intro r;rw [r,List.length_nil,Nat.mul_zero] at den;omega
  have high:=Nat.le_trans den (Nat.mul_le_mul_left D b)
  have LE:=l.length_le
  refine ⟨s',l,?_,high,?_,h.rolls a pos k⟩
  · have c:=Nat.le_trans high (Nat.mul_le_mul_left D (Nat.mul_le_mul_right s'.length LE))
    apply Nat.le_of_mul_le_mul_left _ sp
    rw [Nat.mul_left_comm]
    exact c
  rw [List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul LE LE) den
end
end Aperture101.Meridian

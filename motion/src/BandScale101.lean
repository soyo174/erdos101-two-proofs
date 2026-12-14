import BandStar101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


def cols (t : List E) (a : E → V) (u : V → K) := bank t (fun e => u (a e))

structure Scale (s : List V) (t : List E) (a b c : E → V) (u v : V → K) (d m r : Nat)
    : Prop extends Sides s t a b c u v where
  dense : s.length*s.length≤d*t.length
  wa : (cols t a u).length≤m
  wb : (cols t b v).length≤m
  row : ∀e∈t, fiber s u (a e)≤r
  cap : m*r≤d*s.length

def scaleFee (d : Nat) := (4*d)*(4*d) + ((4*d)*(4*d))*((4*d)*(4*d))

theorem Sides.scale (z : Sides s t a b c u v) (size : s.length*s.length≤d*t.length)
    (np : 0<s.length) (dp : 0<d) :
    ∃l : List E,l.Sublist t ∧ ∃m r, Scale s l a b c u v (scaleFee d) m r := by
  obtain ⟨T,hT,level,cmp⟩ := z.steady size
  obtain ⟨L,hL,big,i,_,back⟩ := star (z.thin hT) level np
  let q := 4*d
  let M := fiber s u i
  let A := cols L a u
  let B := cols L b v
  have mid (e : E) (he : e∈L) : M≤q*fiber s v (b e) ∧ fiber s v (b e)≤q*M := by
    obtain ⟨f,hf,h1,h2⟩ := back e he
    obtain ⟨p,r⟩ := cmp f hf
    unfold Comparable at p r
    rw [h1,h2] at p
    rw [h1,h2] at r
    exact ⟨p,r⟩
  have wa : A.length*M≤q*q*s.length := by
    refine bins (a:=a) (u:=u) fun e he => ?_
    rw [Nat.mul_assoc]
    exact Nat.le_trans (mid e he).1 (Nat.mul_le_mul_left _ (cmp _ (hL.subset he)).2)
  have wb : B.length*M≤q*s.length := bins (a:=b) (u:=v) fun e he => (mid e he).1
  let m := max A.length B.length
  have wc : m*M≤q*q*s.length := by
    have p : q≤q*q := Nat.le_mul_of_pos_right _ (by unfold q;omega)
    have h := Nat.le_trans wb (Nat.mul_le_mul_right s.length p)
    unfold m; cases Nat.le_total A.length B.length with
    | inl e => rw [Nat.max_eq_right e];exact h
    | inr e => rw [Nat.max_eq_left e];exact wa
  refine ⟨L,hL.trans hT,m,q*q*M,z.thin (hL.trans hT),?_,Nat.le_max_left ..,Nat.le_max_right ..,?_,?_⟩
  · have : 2*(2*d)=4*d := by omega
    rw [this] at big
    exact Nat.le_trans big (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · intro e he
    rw [Nat.mul_assoc]
    exact Nat.le_trans (cmp _ (hL.subset he)).1 (Nat.mul_le_mul_left _ (mid _ he).2)
  rw [Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ wc) ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right s.length (Nat.le_add_left ..)
end
end Array101.Band
#print axioms Array101.Band.Sides.scale
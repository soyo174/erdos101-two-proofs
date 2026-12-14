import BandRents101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


variable [Field K] {F : V → Map K}

def Rides (t : List E) (a b c : E → V) (u v : V → K) (F : V → Map K) :=
  ∀e∈t,(F (c e)).atX (u (a e))=v (b e)

variable {R : Nat}
theorem Scale.fair (z : Scale s t a b c u v d m R) (h : Rides t a b c u v F)
    (o : l.Sublist t) (p : Map K) :
    m*(block l (fun e => F (c e)) p).length ≤ d*(s.length*s.length) := by
  let w := fun e => F (c e)
  let L := block l w p
  have st : L.Sublist t := OrderCut.sub.trans o
  have r := z.toSides.thin st
  have price : L.length ≤ (bank L b).length*R := by
    refine simpleToll r.atA r.nd (fun _ e => z.row _ (st.subset e))
      (fun _ h _ q x y => r.ab _ h _ q y x) ?_
    intro e he f hf eq
    have x : (w e).atX (u (a e))=v (b e) := h e (st.subset he)
    have y : (w f).atX (u (a f))=v (b f) := h f (st.subset hf)
    rw [show w e=p from (select_in he).2,eq] at x
    rw [show w f=p from (select_in hf).2] at y
    exact Map.injective (x.trans y.symm)
  refine Nat.le_trans (Nat.mul_le_mul_left m price) ?_
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul (bank_small r.atB) z.cap) (Nat.le_of_eq (by grind))

theorem Scale.earns (z : Scale s t a b c u v d m R) (h : Rides t a b c u v F)
    (np : 0<s.length)
    (p : Map K) (hp : p∈bank (school t c s.length (2*d)) (fun e => F (c e))) :
    m ≤ (2*d*d)*hits (cols t a u) (cols t b v) p := by
  obtain ⟨e,he,rfl⟩ := bank_in.mp hp
  obtain ⟨et,quota⟩ := select_in he
  let L := block t c (c e)
  let f := fun g => u (a g)
  have st : L.Sublist t := OrderCut.sub
  have r := z.toSides.thin st
  have lo : L.length ≤ (bank L f).length*R :=
    simpleToll r.atA r.nd (fun _ e => z.row _ (st.subset e))
      (fun _ h _ q _ eq => r.ac _ h _ q eq ((select_in h).2.trans (select_in q).2.symm))
      (fun _ _ _ _ eq => eq)
  have fit : (bank L f).length ≤ hits (cols t a u) (cols t b v) (F (c e)) := by
    refine (OrderCut.nodup L f).length_le_of_subset ?_
    intro y hy
    obtain ⟨g,hg,rfl⟩ := bank_in.mp hy
    obtain ⟨gt,q⟩ := select_in hg
    refine picked.mpr ⟨owns gt _,?_⟩
    have d := h g gt
    rw [q] at d
    exact bank_in.mpr ⟨g,gt,d.symm⟩
  have p : s.length ≤ 2*d*((bank L f).length*R) :=
    Nat.le_trans quota (Nat.mul_le_mul_left _ lo)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ fit)
  apply Nat.le_of_mul_le_mul_left _ np
  rw [Nat.mul_comm s.length m]
  refine Nat.le_trans (Nat.mul_le_mul_left m p) ?_
  calc
    _ = 2*d*((bank L f).length*(m*R)) := by grind
    _ ≤ 2*d*((bank L f).length*(d*s.length)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z.cap)
    _ = _ := by grind

def Single (t : List E) (c : E → V) (F : V → Map K) :=
  (∃m,∀e∈t,(F (c e)).m=m) ∨ (∃x z,∀e∈t,(F (c e)).atX x=z)

theorem gather {Z : List (Map K)} (nd : Z.Nodup) (p : Pencil Z)
    (l : List E) (c : E → V) (F : V → Map K) :
    ∃L : List E,L.Sublist l ∧
    total Z (fun u => (block l (fun e => F (c e)) u).length)≤L.length ∧ Single L c F := by
  let w := fun e => F (c e)
  refine ⟨Hol.select l (fun e => w e∈Z),List.filter_sublist,?_,?_⟩
  · refine Nat.le_trans ?_ (booked_le nd l w (·∈Z))
    refine total_mono Z fun u hu => ?_
    rw [if_pos hu];exact Nat.le_refl _
  rcases p with ⟨m,h⟩|⟨x,z,h⟩
  · exact Or.inl ⟨m,fun _ he => h _ (select_in he).2⟩
  exact Or.inr ⟨x,z,fun _ he => h _ (select_in he).2⟩

end
end Array101.Band
#print axioms Array101.Band.Scale.fair
#print axioms Array101.Band.Scale.earns
#print axioms Array101.Band.gather
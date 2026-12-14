import ApertureReach101
/- Bounded congestion for any prescribed pair of separated coordinates. -/
namespace Aperture101.Burst
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}


variable {A N L : Nat}

structure Arena (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (A H : Nat) : Prop where
  graph : FrameGraph s t (point x y)
  shines : Shines t x y Z
  gap : Gap dots t x
  box : ∀i∈s, Box (A:K) (x i)
  size : 1≤A
  cost : 1≤H

theorem Arena.top (ar : Arena s t x y Z A H) (et : e∈t)
    (gd : good s t x y Z H e) : AtMark s t x y Z (A:K) H e :=
  ⟨ar.graph,ar.shines,ar.gap,ar.box,by have := cast_le (K:=K) ar.size;grind,
    ar.cost,et,gd⟩

def Off (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (H N L : Nat) (i j : V) (e : Quad V) :=
  good s t x y Z H e ∧ attends e i ∧ 1≤(N:K)*rad (x j-x i) ∧
    ∃f∈t, attends f j ∧ Radar.dist s x y Z e f≤L

def cap (A H N L : Nat) := 2*(price H (loops A N)*L)

theorem Arena.single (ar : Arena s t x y Z A H) (hn : 0<N) (L : Nat) (i j : V) :
    (part t (Off s t x y Z H N L i j)).length ≤ cap A H N L := by
  by_cases nil : part t (Off s t x y Z H N L i j)=[]
  · simp [nil]
  obtain ⟨e,eh,outer⟩ := Radar.high nil (fun g=>rad (cross x y i j-(Z g).1))
  obtain ⟨et,gd,ei,gap,f,ft,fj,close⟩ := mem.mp eh
  have top := ar.top et gd
  let r := rad (cross x y i j-(Z e).1)
  let B (σ : K) := beam t Z e i σ (2*r)
  have in_beam (σ : K) (sg : Sign σ) :
      (part t fun g=>g∈B σ).length≤price H (loops A N)*L := by
    refine Nat.le_trans ((cell ar.graph.nd).length_le_of_subset
      (show (part t fun g=>g∈B σ)⊆B σ from fun _ h=>(mem.mp h).2)) ?_
    exact Nat.le_trans (top.reach ar.size hn ft ei fj sg gap) (Nat.mul_le_mul_left _ close)
  rw [cap,Nat.two_mul]
  refine Nat.le_trans ?_ (Nat.add_le_add (in_beam 1 (.inl rfl)) (in_beam (-1) (.inr rfl)))
  apply Radar.count_union
  intro g gt off
  have a := (rad_box _ _).mp (outer g (mem.mpr ⟨gt,off⟩))
  have c := (rad_box _ _).mp (Std.le_refl (rad (cross x y i j-(Z e).1)))
  have p : g∈pencil t i := mem.mpr ⟨gt,off.2.1⟩
  unfold Box at a c
  rcases (Std.le_total : (Z e).1 ≤ (Z g).1 ∨ (Z g).1 ≤ (Z e).1) with h|h
  · exact .inl (on_beam.mpr ⟨p,by grind,by unfold r;grind⟩)
  · exact .inr (on_beam.mpr ⟨p,by grind,by unfold r;grind⟩)


def Hit (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (H N L : Nat) (bad : List (V×V)) (e : Quad V) :=
  ∃w∈bad, Off s t x y Z H N L w.1 w.2 e

theorem Arena.hits (ar : Arena s t x y Z A H) (hn : 0<N) (L : Nat) (bad : List (V×V)) :
    (part t (Hit s t x y Z H N L bad)).length ≤ bad.length*cap A H N L := by
  let B (e : Quad V) (w : V×V) := Off s t x y Z H N L w.1 w.2 e
  have lim : (part t (Hit s t x y Z H N L bad)).length ≤
      mass t (fun e=>mass bad fun w=>tick (B e w)) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    unfold tick
    split
    · rename_i h
      obtain ⟨w,l,j⟩ := h
      exact List.length_pos_of_mem (mem.mpr ⟨l,j⟩ : w∈part bad (B e))
    · omega
  rw [Harvest.flip] at lim
  refine Nat.le_trans lim ?_
  rw [←mass_const bad]
  apply mass_mono
  intro w _
  rw [Harvest.mtick]
  exact ar.single hn L w.1 w.2

def Trusted (s : List V) (t P : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (H N L : Nat) (bad : List (V×V)) :=
  P.Sublist t ∧ (∀e∈P, good s t x y Z H e) ∧
    ∀e∈P, ∀f∈t, Radar.dist s x y Z e f≤L →
    ∀i j, (i,j)∈bad → attends e i → attends f j → (N:K)*rad (x j-x i)<1

theorem Arena.prune (ar : Arena s t x y Z A H) (hn : 0<N) (L : Nat)
    (bad : List (V×V)) :
    ∃P, Trusted s t P x y Z H N L bad ∧
      H*t.length ≤ H*P.length+s.length*(2*s.length)+H*(bad.length*cap A H N L) := by
  let keep := fun e=>good s t x y Z H e ∧ ¬Hit s t x y Z H N L bad e
  refine ⟨part t keep,⟨List.filter_sublist,fun _ h=>(mem.mp h).2.1,?_⟩,?_⟩
  · intro e he f hf m i j p u v
    obtain ⟨_,g,q⟩ := mem.mp he
    apply Classical.byContradiction
    intro h
    exact q ⟨(i,j),p,g,u,show 1≤(N:K)*rad (x j-x i) by grind, f,hf,v,m⟩
  · have u := Radar.count_union t (p:=fun e=>¬keep e)
      (q:=fun e=>¬good s t x y Z H e) (w:=Hit s t x y Z H N L bad)
      (by intro e _;unfold keep;grind)
    have w := Nat.mul_le_mul_left H u
    rw [Nat.mul_add] at w
    have c := Nat.mul_le_mul_left H (ar.hits hn L bad)
    have d := deleted ar.graph Z H
    have a := congrArg (H*·) (balance t keep)
    rw [Nat.mul_add] at a
    omega


theorem restrict {D : Nat} (hd : 0<D) (ha : 0<A) (hn : 0<N)
    (g : FrameGraph s t (point x y)) (sh : Shines t x y Z)
    (gap : Gap dots t x) (bd : ∀i∈s, Box (A:K) (x i))
    (dense : s.length*s.length ≤ D*t.length)
    (bad : List (V×V))
    (rare : 4*D*(bad.length*cap A (8*D) N L) ≤ s.length*s.length) :
    ∃P, Trusted s t P x y Z (8*D) N L bad ∧ s.length*s.length ≤ 2*D*P.length := by
  have ar : Arena s t x y Z A (8*D) := ⟨g,sh,gap,bd,ha,by omega⟩
  obtain ⟨P,p,h⟩ := ar.prune hn L bad
  refine ⟨P,p,?_⟩
  rw [Nat.mul_assoc 8,Nat.mul_assoc 8,Nat.mul_assoc 8,
    show s.length*(2*s.length)=2*(s.length*s.length) by grind] at h
  rw [Nat.mul_assoc 4] at rare
  rw [Nat.mul_assoc 2]
  omega

end
end Aperture101.Burst

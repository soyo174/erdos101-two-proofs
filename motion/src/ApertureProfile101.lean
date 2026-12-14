import ApertureSleeve101
/- Quantitative size, motion control and algebraicity on every shell. -/
namespace Aperture101.Horizon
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

variable {A N L : Nat} {Tag : Type} {aa bb cc : V→Tag} {l : List V}

open Burst Radar
variable {B D k J G : Nat} {U : Nat→List (Quad V)} {W : List (Quad V)}

theorem crowded (g : FrameGraph s t (point x y)) (sh : Shines t x y Z)
    (sep : Gap dots t x) (hi : i∈s) (md : ∀j∈s,2*k≤(pencil t j).length) :
    2*k≤s.length ∧ k*k≤t.length := by
  let W := (pencil t i).map (Trace.nearEnd i)
  have tips {e : Quad V} (he : e∈pencil t i) :=
    Trace.ends_info (g.g.properE _ (mem.mp he).1) i
  have nd : W.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (pencil t i).Nodup from cell g.nd)
    intro e f he hf ne eq
    exact ne (two_labels g sh sep (mem.mp he).1 (mem.mp hf).1 (mem.mp he).2
      (mem.mp hf).2 (tips he).1 (eq ▸ (tips hf).1) (tips he).2.2.1)
  have many : 2*k≤W.length := by unfold W;rw [List.length_map];exact md _ hi
  have incl : W⊆s := by
    intro j hj
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hj
    exact incident_mem g (mem.mp h).1 (tips h).1
  refine ⟨Nat.le_trans many (nd.length_le_of_subset incl),?_⟩
  have a : mass W (fun _=>2*k) ≤ mass W (fun j=>mass t fun e=>tick (attends e j)) := by
    apply mass_mono
    intro j h
    rw [Harvest.mtick];exact md j (incl h)
  rw [mass_const,Harvest.flip] at a
  have b : mass t (fun e=>mass W fun j=>tick (attends e j)) ≤ mass t (fun _=>4) := by
    apply mass_mono
    intro e _
    rw [Harvest.mtick];exact ends_le e nd
  rw [mass_const] at b
  have c := Nat.le_trans (Nat.mul_le_mul_right (2*k) many) (Nat.le_trans a b)
  rw [show 2*k*(2*k)=4*(k*k) by grind] at c
  omega

theorem close_self (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Shines t x y Z) (sep : Gap dots t x) (hz : z∈t) : dist s x y Z z z≤4 := by
  have b := closed g thin sh sep hz
  unfold dist
  rw [←Harvest.mtick]
  refine Nat.le_trans (mass_mono ?_) b
  intro i _
  unfold meets tick
  grind

def Profile (u : List V) (F : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (L k : Nat) (z : Quad V) :=
  z∈F ∧ 2*k≤u.length ∧ k*k≤F.length ∧
    ∃P⊆u, P.length≤4096*L ∧ Pins u (pencil F) (normal x Z) P ∧
      ∃p b, Trace.Cascade.chart L (L*k) p u b P F x y Z

theorem Board.profile (h : Board s t x y Z A D J U) (cp : Supremum K)
    (hz : z∈U 0) (pk : 4≤k) (w : Sleeve s t x y Z A D J U k z l P) :
    Profile l P x y Z (limitSize A D) k z := by
  obtain ⟨_,pt,bound,g,thin,md,_,cont⟩ := w.patch
  have ar := h.arena
  have zt := (h.ins (Nat.zero_le J)).subset hz
  have a := cont _ hz (Nat.le_trans (close_self ar.graph h.thin ar.shines ar.gap zt) pk)
  have sh : Shines P x y Z := fun _ p=> ar.shines _ (pt.subset p)
  have gap : Gap dots P x := fun _ p _ q => ar.gap _ (pt.subset p) _ (pt.subset q)
  obtain ⟨lo,fan⟩ := crowded g sh gap (g.g.vertices _ a).1 md
  let B := limitSize A D
  have lim : 0<B*k := by change 0<limitSize A D*k;omega
  have bp : 0<B := Nat.pos_of_mul_pos_right lim
  have num : l.length≤8*B*k := by rw [Nat.mul_assoc]; unfold B;omega
  obtain ⟨pins,sub,mx,pi⟩ := (mesh_of g sh gap md).pins (by omega) cp num
  obtain ⟨p,exp,b,incl,cost,gen⟩ := rulers g thin sh gap bound lim
    (show 0<8*B by omega) (by omega : 2≤k) (by rw [Nat.mul_assoc];unfold B;omega) md
  have field := Trace.Cascade.compressed (k:=b) g sh sub pi gap
    (fun S j hj => Trace.Cascade.control g sh gap S (gen j hj))
  exact ⟨a,lo,fan,pins,sub,mx,pi,p,b,exp,incl,cost,gen,field⟩

end
end Aperture101.Horizon

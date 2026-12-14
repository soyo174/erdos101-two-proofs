import ApertureBridge101
import ApertureFrameDefs101
/- Concrete interface with the supplied Geometry101.lean. Use the
Geometry101 import instead of ...Defs101 in the original project. -/
namespace Aperture101.Net
open Lean.Grind Classical CapSupply101 CapVal101 CapViewAD101
open CapBall101 (convert)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {F V E : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
variable {s : List V} {t : List E} {x y : V → F} {g a : E → F} {r : E → Quad V}

def dots : Row V (CapAD101.Quad V) :=
  ⟨CapAD101.Quad.a,CapAD101.Quad.b,CapAD101.Quad.c,CapAD101.Quad.d⟩

def Shines (l : List (CapAD101.Quad V)) (x y : V → F) (Z : CapAD101.Quad V → F×F) :=
  ∀ e ∈ l, ∀ i, (convert e).Uses i → y i = (Z e).1*x i+(Z e).2

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.record (h : Shown s t x y g a r) :
    FrameGraph s (records t (script r)) (point x y) ∧ ThinLines s (point x y) ∧
    ∃ Z, Shines (records t (script r)) x y Z := by
  have d := h.projection
  have pt := h.points
  have vertical (i) (hi : i ∈ s) : CapAD101.pop s (fun j => x j = x i) ≤ 4 := by
    rw [pop_filter]
    have tiny : part s (fun j => x j = x i) ⊆ [i] := by
      intro j hj
      obtain ⟨v,m⟩ := mem.mp hj
      exact List.mem_singleton.mpr (h.clear.1 _ v _ hi m)
    exact Nat.le_trans ((cell h.sn).length_le_of_subset tiny) (by simp)
  refine ⟨record_frame d pt,no_five d pt vertical,?_⟩
  have p (e : CapAD101.Quad V) : ∃ z : F×F, e ∈ records t (script r) →
      ∀ i, (convert e).Uses i → y i = z.1*x i+z.2 := by
    by_cases he : e ∈ records t (script r)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact ⟨(g j,a j),fun _ _ v => ((h.marks _ hj).2 _ (script_use.mp v)).2⟩
    · exact ⟨(0,0),fun v => absurd v he⟩
  exact ⟨fun e => (p e).choose,fun e => (p e).choose_spec⟩

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem record_gap (h : Gap (toRow r) t x) : Gap dots (records t (script r)) x := by
  intro e he f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  exact h _ hi _ hj

/-- Source: CapSupply101.Original from Erdos101Adapter.originalOfSet.
All output marks still use precisely their original physical labels by
Net.original. Their orientation is now compatible with FrameGraph, and
the chart has unit-spaced horizontal role intervals. -/
theorem normalized (D : Nat) (hp : 0 < D) :
    ∃ B A N : Nat, 0 < B ∧ 0 < A ∧ ∀ o : Original V E F,
    N < o.s.length → o.s.length*o.s.length ≤ D*o.lines.length →
    ∃ (l : List V) (u : List (CapAD101.Quad V)) (X Y : V → F) (Z : CapAD101.Quad V → F×F),
      l ⊆ o.s ∧ l.length ≤ o.s.length ∧ o.s.length*o.s.length ≤ B*u.length ∧
      u.length ≤ l.length*l.length ∧ l.length*l.length ≤ B*u.length ∧
      FrameGraph l u (point X Y) ∧ ThinLines l (point X Y) ∧
      Shines u X Y Z ∧ Gap dots u X ∧ ∀ i ∈ l, Box (A:F) (X i) := by
  obtain ⟨B,A,N,hb,ha,obtain'⟩ := original (V:=V) (E:=E) (F:=F) D hp
  refine ⟨B,A,N,hb,ha,?_⟩
  intro o n sz
  obtain ⟨l,u,r,X,Y,G,C,vl,_us,rate,area,_labels,showing,gap,box⟩ := obtain' o n sz
  obtain ⟨graph,thin,Z,sh⟩ := showing.record
  have len : (records u (script r)).length = u.length := List.length_map _
  have bound := showing.sn.length_le_of_subset vl
  have rich := Nat.le_trans (Nat.mul_le_mul bound bound) rate
  refine ⟨l,_,X,Y,Z,vl,bound,?_,?_,?_,graph,thin,sh,record_gap gap,box⟩ <;> rwa [len]

end
end Aperture101.Net

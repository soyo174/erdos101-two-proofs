import AbelBranch101
namespace Array101.Abel.Chase
open Lean.Grind Classical Aperture101
open Lean.Grind.IntModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
open Array101.Abel.Monochrome
open Array101.Abel.Lattice (Vector Slot unit row eval eval_sub eval_add eval_scaled eval_zero eval_unit)
noncomputable section
set_option maxHeartbeats 1100000
variable {E V G : Type} [IntModule G] {s : List V} {t : List E} {r : Row V E}
  {a b c : V → G} {x y z : Vector V}
variable {i : Fin 3} {u v w : V} {m n : Nat} {L : Nat → Nat} {p : Nat → G → Prop}

open CapVal101 CapViewAD101 Aperture101.Burst
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {l : List (Quad V)} {x' y' : V → K} {Z : Quad V → K × K}

open Array101.Hol
variable {d k J M A : Nat}

variable {F : List (Quad V)} {e f : Quad V}

def maxPrice (M : Nat) := let n := M+M+(M+M)+2; n+n+n

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sharpen (sz : 0 < s.length) (fr : FrameGraph s l (point x' y'))
    (sl : F.Sublist l) (dense : s.length^2 ≤ d*F.length)
    (one : ∀ e∈F, Hits l L M i e u) :
    ∃ S : List (Quad V), S.Sublist l ∧ s.length^2 ≤ fare d*S.length ∧
      ∀ e ∈ S, ∀ f ∈ S, Close l L (maxPrice M) e f := by
  have pair : ∀ e ∈ F, ∀ f ∈ F, Near l dots L i (rod i e) (rod i f) (M+M) := by
    intro e he f hf
    exact Near.join (one e he) (Near.flip (one f hf))
  have aa (e f : Quad V) (h : e.a=f.a) : Near l dots L 0 e.a f.a (M+M) :=
    h ▸ Near.refl _ _ _ _ _ _
  have bb (e f : Quad V) (h : e.b=f.b) : Near l dots L 1 e.b f.b (M+M) :=
    h ▸ Near.refl _ _ _ _ _ _
  have cc (e f : Quad V) (h : e.c=f.c) : Near l dots L 2 e.c f.c (M+M) :=
    h ▸ Near.refl _ _ _ _ _ _
  have R := fr.restrict (List.Sublist.refl _) sl (fun _ h => fr.g.vertices _ (sl.subset h))
  suffices ∃ S : List (Quad V), S.Sublist F ∧ s.length^2 ≤ fare d*S.length ∧
      ∀ e ∈ S, ∀ f ∈ S, Close l L (maxPrice M) e f by
    obtain ⟨S,h,c,t⟩ := this
    exact ⟨S,h.trans sl,c,t⟩
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl
  · exact assemble (X:=Quad.b) (Y:=Quad.c) sz R.nd dense
      (fun e he => ⟨(R.g.vertices _ he).2.1,(R.g.vertices _ he).2.2.1⟩)
      (fun i hi j hj a b => R.uq _ hi _ hj (i.b,i.c) (by simp [edges]) (by simp [edges,a,b]))
      (fun e he f hf p => ofAB (sl.subset he) (sl.subset hf) (pair _ he _ hf) (bb e f p))
      (fun e he f hf p => ofAC (sl.subset he) (sl.subset hf) (pair _ he _ hf) (cc e f p))
  · exact assemble (X:=Quad.a) (Y:=Quad.c) sz R.nd dense
      (fun e he => ⟨(R.g.vertices _ he).1,(R.g.vertices _ he).2.2.1⟩)
      (fun i hi j hj a b => R.uq _ hi _ hj (i.a,i.c) (by simp [edges]) (by simp [edges,a,b]))
      (fun e he f hf p => ofAB (sl.subset he) (sl.subset hf) (aa e f p) (pair _ he _ hf))
      (fun e he f hf p => ofBC (sl.subset he) (sl.subset hf) (pair _ he _ hf) (cc e f p))
  exact assemble (X:=Quad.a) (Y:=Quad.b) sz R.nd dense
    (fun e he => ⟨(R.g.vertices _ he).1,(R.g.vertices _ he).2.1⟩)
    (fun i hi j hj a b => R.uq _ hi _ hj (i.a,i.b) (by simp [edges]) (by simp [edges,a,b]))
    (fun e he f hf p => ofAC (sl.subset he) (sl.subset hf) (aa e f p) (pair _ he _ hf))
    (fun e he f hf p => ofBC (sl.subset he) (sl.subset hf) (bb e f p) (pair _ he _ hf))

def Restricted (V K : Type) [Field K] [LE K] (D A J P : Nat) (L : Nat → Nat) (M : Nat) :=
  ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
    ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
    (∀ i∈s,Box (A:K) (x i)) →
    ∃ S : List (Quad V), S.Sublist t ∧ s.length^2 ≤ P*S.length ∧
      ∀ e ∈ S, ∀ f ∈ S, Close t L M e f

/-- Uniform quantitative collapse. Even the density and order thresholds
are independent of the growth law imposed on the D-cancellation step. -/
theorem concentrate (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (hd : 0<D) (ha : 0<A) :
    ∃ J P : Nat, 0<J ∧ 0<P ∧ ∀ L:Nat → Nat, ∃ M:Nat, Restricted V K D A J P L M := by
  obtain ⟨J,hJ,get⟩ := chargeable law bar cp (2*D) A (by omega) ha
  have d : 0 < 2*D*3*(3*J) := Nat.mul_pos (by omega) (by omega)
  have z : 0 < 2*(2*D*3*(3*J)) := by omega
  refine ⟨J,_,hJ,(show 0 < fare (2*D*3*(3*J)) from Nat.mul_pos z z),?_⟩
  intro L
  obtain ⟨M,claim⟩ := get L
  refine ⟨maxPrice M,?_⟩
  intro s t x y Z size den fr thin sh gap bnd
  obtain ⟨i,v,_,many⟩ := crowded claim hJ size den fr thin sh gap bnd
  exact sharpen (F:=select t (fun e => Hits t L M i e v)) (i:=i) (u:=v)
    (Nat.lt_of_lt_of_le hJ size) fr List.filter_sublist many (fun _ h => (selected.mp h).2)

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.sharpen
#print axioms Array101.Abel.Chase.concentrate
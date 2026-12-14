import BandProject101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open CapAD101 (Quad)
open Aperture101 Aperture101.Meridian
open Array101.Hol.Physical (Barrier sides)
open CapVal101 CapViewAD101
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t : List (Quad V)} {a b c j : Quad V → V} {u v x y : V → K}
  {F : V → Map K} {w : Quad V → K×K} {R : K} {n d k A : Nat}

open Aperture101.Net (dots)
variable {i o r q b' p : Role} {I : Nat}

structure Turn (V : Type) (i o r q b' p : Role) (k : Nat) : Prop where
  different : [r,q,b',p].Nodup
  way : r=i ∧ q=o ∨ r=o ∧ q=i
  view : View (V:=V) k (name r) (name q) (name b') (name p)

theorem pivot (V : Type) (i o : Role) (ne : i≠o) :
    ∃r q b' p k, Turn V i o r q b' p k := by
  cases i <;> cases o
  · exact (ne rfl).elim
  · exact ⟨.A,.B,.C,.D,0,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.A,.C,.B,.D,0,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inr ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.D,.A,.B,.C,3,
      by simp,.inr ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.A,.B,.C,.D,0,
      by simp,.inr ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact (ne rfl).elim
  · exact ⟨.B,.C,.D,.A,1,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.B,.D,.C,.A,1,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inr ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.C,.A,.D,.B,2,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inr ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.B,.C,.D,.A,1,
      by simp,.inr ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact (ne rfl).elim
  · exact ⟨.C,.D,.A,.B,2,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.D,.A,.B,.C,3,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.D,.B,.A,.C,3,
      by simp,.inl ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inr ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact ⟨.C,.D,.A,.B,2,
      by simp,.inr ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,
      .inl ⟨fun _ => rfl,fun _ => rfl⟩⟩
  · exact (ne rfl).elim

theorem disjoint_at (g : Gap dots t x) (ne : i≠o) :
    isolate t x (name i) (name o) := by
  intro e he
  have d := g e he e he
  simp only [dots] at d
  cases i <;> cases o <;> simp only [name] <;> grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Gridknown (g : Grid s t x y w R i o d I) (r : Role) : known s t (name r) := by
  obtain ⟨a,b,Z,z⟩ := g.physical
  intro e he
  obtain ⟨m,n,l,p⟩ := z.gr.g.vertices e he
  cases r <;> first | exact m | exact n | exact l | exact p

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Gridtrack (g : Grid s t x y w R i o d I) (r : Role) :
    traced t x y w (name r) := by
  intro e he
  apply g.rows e he
  cases r <;> simp [Hit,name,dots]
end
end Array101.Band
#print axioms Array101.Band.pivot
#print axioms Array101.Band.disjoint_at
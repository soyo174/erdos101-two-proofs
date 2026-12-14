import BandChase101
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

theorem coalesce (law : Abel.NoCode V K) (bar : Barrier V K) (cp : Supremum K)
    (hd : 0<d) (ha : 0<A) (k : Nat) :
    ∃J P:Nat,0<J ∧ 0<P ∧ ∀{s:List V} {t:List (Quad V)}
      {a b c j : Quad V → V} {u v x y : V → K} {F : V → Map K} {Z : Quad V → K×K},
      J≤s.length → s.length^2≤d*t.length →
      Raw s t x y Z (A:K) → Sides s t a b c u v → Rides t a b c u v F →
      Guard t a b c j u v F → View k a b c j →
      ∃L : List (Quad V),L.Sublist t ∧ s.length^2≤P*L.length ∧
        ∀e∈L,∀f∈L,u (a e)=u (a f) ∧ v (b e)=v (b f) := by
  obtain ⟨B,bp,shrink⟩ := squeeze K d hd
  obtain ⟨J,P,p,q,h⟩ := coil law bar cp (B*2) A k (by omega) ha
  obtain ⟨M,g⟩ := h (fun _ => 0)
  refine ⟨J,P,p,q,?_⟩
  intro s t a b c j u v x y F Z big dense sample tri on guard view
  obtain ⟨W,o,strength,one⟩ := shrink (Nat.lt_of_lt_of_le p big)
    (by rwa [←Nat.pow_two]) tri on
  obtain ⟨S,i,profit,ab⟩ := encode (fun e he => on e (o.subset he)) one
  have level : s.length*s.length ≤ B*2*S.length := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans strength (Nat.mul_le_mul_left _ profit)
  have inc := i.trans o
  have src := sample.restrict inc
  obtain ⟨L,take,paid,close⟩ := g big level src.gr src.th src.sh src.gp src.bx
  have cut : Guard S a b c j u v F :=
    fun _ e _ f => guard _ (inc.subset e) _ (inc.subset f)
  exact ⟨L,take.trans inc,paid,fun _ e _ f =>
    chase cut view ab (take.subset e) (take.subset f) (close _ e _ f)⟩

end
end Array101.Band
#print axioms Array101.Band.coalesce
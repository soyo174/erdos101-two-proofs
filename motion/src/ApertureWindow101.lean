import AperturePrecision101
import ApertureReachBall101
/- Dense windows in which any equal triple of sparse colors forces close ratios.
   The window density does NOT depend on its size, precision, or color alphabet. -/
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

variable {A N L : Nat} {G : Type} {aa bb cc : V→G} {l : List V}


theorem window (V : Type) (cp : Supremum K) (D A : Nat) (hd : 0<D) (ha : 0<A) :
    ∃ B:Nat, 0<B ∧ ∀ k:Nat, ∀ ε:K, 0<ε → ∃ J:Nat, 0<J ∧
      ∀ (G : Type) (s : List V) (t : List (Quad V)) (x y : V→K)
        (Z : Quad V→K×K) (a b c : V→G),
        J≤s.length → s.length*s.length≤D*t.length →
        FrameGraph s t (point x y) → ThinLines s (point x y) → Shines t x y Z →
        Gap dots t x → (∀i∈s,Box (A:K) (x i)) →
        J*(debts s t a b c).length≤s.length*s.length →
        ∃ (u : List V) (P : List (Quad V)), u.Sublist s ∧ P.Sublist t ∧
          FrameGraph u P (point x y) ∧ ThinLines u (point x y) ∧ k≤u.length ∧
          u.length*u.length≤B*P.length ∧ u.length≤B*(k+1) ∧
          ∀e∈P,∀f∈P,a e.a=a f.a → b e.b=b f.b → c e.c=c f.c →
            Box ε (Aperture101.ratio dots x e-Aperture101.ratio dots x f) := by
  refine ⟨tax A (8*D) (2*D),by unfold tax;omega,?_⟩
  intro k ε ep
  obtain ⟨N,hn,pay⟩ := precision cp (A:K) ep
  let L := 2*reach (2*D) k
  let C := cap A (8*D) N L
  let J := 1+256*(2*D)*(k+1)+4*D*C
  refine ⟨J,by unfold J;omega,?_⟩
  intro G s t x y Z a b c large many frame thin sh gap box rare
  have budget : 4*D*((debts s t a b c).length*cap A (8*D) N L)≤s.length*s.length := by
    rw [Nat.mul_comm _ (cap A (8*D) N L),←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 4*D*C≤J by unfold J;omega)) rare
  obtain ⟨P,w,big⟩ := restrict hd ha hn frame sh gap box many _ budget
  have ar : Arena s t x y Z A (8*D) := ⟨frame,sh,gap,box,ha,by omega⟩
  obtain ⟨u,Q,us,qp,g,v,sz,den,bd,d⟩ := localize ar thin w.1 w.2.1
    (by omega : 0<2*D) (show 256*(2*D)*(k+1)≤s.length by unfold J at large;omega) big
  exact ⟨u,Q,us,qp.trans w.1,g,v,sz,den,bd,w.same hn frame gap box pay qp.subset d⟩

end
end Aperture101.Burst

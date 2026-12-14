import AbelOscillate101
import ApertureDebts101
namespace Array101.Abel.Monochrome
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

open Aperture101.Net (dots Shines)
open CapChart101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open CapBall101 (convert Reorder)
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {l : List (CapAD101.Quad V)} {Z : CapAD101.Quad V → K × K}
  {Curve : (V → Prop) → Prop}


attribute [local instance] Ring.intCast Semiring.natCast
open Aperture101.Burst

def RadarWindow (V K : Type) [Field K] [LE K] [LT K] (D A : Nat) : Prop :=
  ∃ B:Nat, 0<B ∧ ∀ k:Nat, ∀ ε:K,0<ε → ∃ J:Nat,0<J∧
    ∀ (G:Type) (s : List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K) (a b c:V→G),
      J≤s.length → s.length*s.length≤D*t.length → FrameGraph s t (point x y) →
      ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
      (∀ i∈s,Box (A:K) (x i)) → J*(debts s t a b c).length≤s.length*s.length →
      ∃ (u:List V) (P:List (Quad V)), u.Sublist s ∧ P.Sublist t ∧
        FrameGraph u P (point x y) ∧ ThinLines u (point x y) ∧ k≤u.length ∧
        u.length*u.length≤B*P.length ∧ u.length≤B*(k+1) ∧
        ∀ e∈P,∀ f∈P,a e.a=a f.a → b e.b=b f.b → c e.c=c f.c →
          Box ε (ratio dots x e-ratio dots x f)

def walls (V K : Type) [Field K] [LE K] (D A J : Nat) : Prop :=
  ∀ {G : Type} [IntModule G] {s : List V} {t : List (Quad V)} {x y : V → K}
    {Z : Quad V → K × K} {a b c : V → G},
    J≤s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
    ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
    (∀ i∈s,Box (A:K) (x i)) →
    (∀ e∈t,a e.a+b e.b=c e.c) → exitTest t a c →
    s.length*s.length < J*(debts s t a b c).length

theorem block (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (ha : 0 < A) (window : RadarWindow V K D A) :
    ∃ J : Nat, 0 < J ∧ walls V K D A J := by
  obtain ⟨B,hB,run⟩ := window
  obtain ⟨k,go⟩ := oscillate law bar cp hB
  have pa : 0 < (A:K) := by
    cases A
    · contradiction
    · grind
  obtain ⟨ε,p,fail⟩ := go (B*(k+1)) (A:K) pa
  obtain ⟨J,hJ,get⟩ := run k _ p
  refine ⟨J,hJ,?_⟩
  intro G g s t x y Z a b c size dense fr thin sh gap bx add leave
  apply Nat.lt_of_not_ge
  intro pay
  obtain ⟨u,P,us,pt,r,t',big,cost,small,narrow⟩ :=
    get G s t x y Z a b c size dense fr thin sh gap bx pay
  exact fail (Z:=Z) (a:=a) (b:=b) (c:=c) big cost small r t'
    (fun _ h => sh _ (pt.subset h)) (fun _ h _ j => gap _ (pt.subset h) _ (pt.subset j))
    (fun _ h => bx _ (us.subset h)) (fun _ h => add _ (pt.subset h))
    (fun _ h _ j => leave _ (pt.subset h) _ (pt.subset j)) narrow

end
end Array101.Abel.Monochrome
#print axioms Array101.Abel.Monochrome.block
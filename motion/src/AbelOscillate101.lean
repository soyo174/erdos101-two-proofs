import AbelFocus101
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


def wide (K : Type) [Field K] (B N : Nat) (s : List V) (l : List (Quad V)) :=
  ∃ x y : V → K, FrameGraph s l (point x y) ∧ ThinLines s (point x y) ∧
    N ≤ s.length ∧ s.length^2 ≤ B*l.length

theorem oscillate (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (hd : 0 < d) : ∃ k : Nat, ∀ h : Nat, ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
    ∀ {s : List V} {l : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    ∀ {G : Type} [IntModule G] {a b c : V → G},
    k ≤ s.length → s.length*s.length ≤ d*l.length → s.length ≤ h →
    FrameGraph s l (point x y) → ThinLines s (point x y) →
    Shines l x y Z → Gap dots l x → (∀ v ∈ s, Box R (x v)) →
    (∀ e ∈ l, a e.a + b e.b = c e.c) → exitTest l a c →
    (∀ e ∈ l, ∀ f ∈ l, a e.a = a f.a → b e.b = b f.b → c e.c = c f.c →
      Box ε (ratio dots x e - ratio dots x f)) → False := by
  have hd' : 0 < tariff d :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) hd)))
  obtain ⟨M,halt⟩ := bar _ hd'
  obtain ⟨N,get⟩ := focus law hd M
  refine ⟨N+1,?_⟩
  intro h R rp
  apply Classical.byContradiction
  intro nope
  have supply : ∀ ε : K, 0 < ε → ∃ (s : List V) (l : List (Quad V)),
      wide K (tariff d) M s l ∧ Ground dots s l ∧ s.length ≤ h ∧ l.length ≤ h^2 ∧
      Narrow dots s l R ε := by
    intro ε ep
    apply Classical.byContradiction
    intro absent
    refine nope ⟨ε,ep,?_⟩
    intro s l x y Z G inst a b c big dense bound fr thin sh gap bx add leave quiet
    obtain ⟨u,F,us,fl,R',th,long,cost,same⟩ := get big dense fr thin sh gap add leave
    have cap := Nat.le_trans us.length_le bound
    refine absent ⟨u,F,⟨x,y,R',th,Nat.le_of_lt long,cost⟩,R'.g.vertices,cap,
      Nat.le_trans (Hol.Physical.sides R').2.2 (Nat.pow_le_pow_left cap _),x,y,
      fun _ i _ j => gap _ (fl.subset i) _ (fl.subset j), fun _ i => bx _ (us.subset i),
      Hol.Physical.spread th,?_,?_⟩
    · intro e he
      have on := sh _ (fl.subset he)
      have a : On x y (Z e) e.a := on _ (.inl rfl)
      have b : On x y (Z e) e.b := on _ (.inr (.inl rfl))
      have c : On x y (Z e) e.c := on _ (.inr (.inr (.inl rfl)))
      have d : On x y (Z e) e.d := on _ (.inr (.inr (.inr rfl)))
      exact ⟨Cross.of_on a b c,Cross.of_on a b d⟩
    intro e he f hf
    obtain ⟨ac,bc,cc⟩ := same _ he _ hf
    exact quiet _ (fl.subset he) _ (fl.subset hf) ac bc cc
  obtain ⟨u,F,⟨x,y,g,t,big,dense⟩,_,all⟩ := extract cp rp h (wide K (tariff d) M) supply
  exact halt _ big u F x y g t (by omega) (Nat.le_trans dense
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))) all

end
end Array101.Abel.Monochrome
#print axioms Array101.Abel.Monochrome.oscillate
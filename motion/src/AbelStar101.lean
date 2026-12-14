import AbelExclude101
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

open Aperture101.Net CapChart101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open CapBall101 (convert Reorder)
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {l : List (CapAD101.Quad V)} {Z : CapAD101.Quad V → K × K}
  {Curve : (V → Prop) → Prop}


/-- Local code separation is enough: c needs to be injective only
on the marks through each fixed physical A label. -/
theorem star (h : NoCode V K) (hd : 0 < d) : ∃ N : Nat,
    ∀ {s : List V} {l : List (CapAD101.Quad V)} {x y : V → K} {Z : CapAD101.Quad V → K × K},
    ∀ {G : Type} [IntModule G] {a b c : V → G},
      N < s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      Shines l x y Z → Gap dots l x →
      (∀ e ∈ l, a e.a + b e.b = c e.c) →
      (∀ e ∈ l, ∀ f ∈ l, c e.c = c f.c → e.a = f.a → e = f) →
      d*l.length < s.length*s.length := by
  have sd : 0 < shade d :=
    Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.mul_pos (by decide) hd)
  obtain ⟨N,ok⟩ := h (shade d) sd
  refine ⟨N,?_⟩
  intro s l x y Z G g a b c long fr thin shines gaps eqn single
  apply Nat.lt_of_not_ge
  intro dense
  obtain ⟨L,sub,large,inj⟩ := prune (a:=c) CapAD101.Quad.c CapAD101.Quad.a fr.nv fr.nd
    (Nat.lt_of_le_of_lt (Nat.zero_le _) long) dense
    (fun e he => ⟨(fr.g.vertices e he).2.2.1,(fr.g.vertices e he).1⟩) single
  have R := fr.restrict (List.Sublist.refl _) sub (fun _ e => fr.g.vertices _ (sub.subset e))
  exact Nat.not_lt_of_ge large (ok (Z:=Z) (a:=a) (b:=b) (c:=c) long R thin
    (fun i hi => shines i (sub.subset hi))
    (fun i hi j hj => gaps i (sub.subset hi) j (sub.subset hj))
    (fun i hi => eqn i (sub.subset hi)) inj)

end
end Array101.Abel

#print axioms Array101.Abel.star
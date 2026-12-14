import AbelCurve101
import ApertureLabels101

/-! Connecting the abelian-grid argument to the actual role chart and
the original finite FrameGraph, without assuming extra disjointness. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem actualWeak
    (h : FrameGraph s l (point x y))
    (add : ∀ e ∈ l, a e.a + b e.b = c e.c)
    (faith : ∀ e ∈ l, ∀ f ∈ l, c e.c = c f.c → e.c = f.c) :
    Weak l dots a b c := by
  refine ⟨add,faith,?_,?_⟩
  · intro e he f hf ha hc
    change e.a = f.a at ha
    change e.c = f.c at hc
    exact h.uq e he f hf (e.a,e.c) (by simp [edges]) (by simp [edges,ha,hc])
  · intro e he f hf hb hc
    change e.b = f.b at hb
    change e.c = f.c at hc
    exact h.uq e he f hf (e.b,e.c) (by simp [edges]) (by simp [edges,hb,hc])

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem actualSharp (h : FrameGraph s l (point x y)) (sh : Shines l x y Z) :
    Sharp l (fun e => (Z e).1) (fun e => (Z e).2) := by
  intro e he f hf eq eq'
  by_cases j : e = f
  · exact j
  obtain ⟨v,hv,off⟩ := h.apart e he f hf j
  have a := sh _ hf _ (.inl rfl)
  have b := sh _ hf _ (.inr (.inl rfl))
  change y f.a = _ at a
  change y f.b = _ at b
  have p := sh _ he v hv
  dsimp [convert] at eq eq' a b
  rw [eq,eq'] at p
  exfalso
  apply off
  rw [coord_expr,p,a,b]
  grind

theorem bindRoles (g : Gap dots l x) :
    ∃ role : V → Role, ∀ e ∈ l, (convert e).Aligned role := by
  let marked := fun (z : CapAD101.Quad V → V) (i : V) => ∃ e ∈ l, z e = i
  let who := fun i => if marked CapAD101.Quad.a i then Role.A else
      if marked CapAD101.Quad.b i then Role.B else if marked CapAD101.Quad.c i then Role.C else Role.D
  refine ⟨who,?_⟩
  intro e he
  have cmp : ∀ j ∈ l, x j.a+1 ≤ x e.b ∧ x j.b+1 ≤ x e.c ∧ x j.c+1 ≤ x e.d :=
    fun j hj => g _ hj _ he
  obtain ⟨_,bc,cd⟩ := cmp _ he
  have ab : ¬marked CapAD101.Quad.a e.b := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have ac : ¬marked CapAD101.Quad.a e.c := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have ad : ¬marked CapAD101.Quad.a e.d := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have bc' : ¬marked CapAD101.Quad.b e.c := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have bd : ¬marked CapAD101.Quad.b e.d := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have cd' : ¬marked CapAD101.Quad.c e.d := by
    rintro ⟨j,hj,q⟩; have := cmp j hj; grind
  have aa : marked CapAD101.Quad.a e.a := ⟨e,he,rfl⟩
  have bb : marked CapAD101.Quad.b e.b := ⟨e,he,rfl⟩
  have cc : marked CapAD101.Quad.c e.c := ⟨e,he,rfl⟩
  change who e.a = _ ∧ who e.b = _ ∧ who e.c = _ ∧ who e.d = _
  simp [who,aa,ab,ac,ad,bb,bc',bd,cc,cd']

theorem actualCurve (hj : HJ 39 (rate d 39)) (pd : 0 < d)
    (h : FrameGraph s l (point x y)) (sh : Shines l x y Z) (gap : Gap dots l x)
    (add : ∀ e ∈ l, a e.a + b e.b = c e.c)
    (faith : ∀ e ∈ l, ∀ f ∈ l, c e.c = c f.c → e.c = f.c)
    (big : start d 39 hj < s.length)
    (dense : s.length*s.length ≤ d*l.length) (draw : Produce l dots 40 Curve) :
    ∃ R, Curve R ∧ s.length*s.length ≤ shade (fee d 39 hj) * pair l dots R :=
  (actualWeak h add faith).curve hj (by decide) pd h.nv h.nd big dense h.g.vertices
    gap (g:=fun e => (Z e).1) (f:=fun e => (Z e).2) (y:=y)
    sh (actualSharp h sh) draw

end
end Array101.Abel

#print axioms Array101.Abel.actualCurve
#print axioms Array101.Abel.bindRoles
import AbelConcentrate101
import PalmDiffuse101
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

open Array101.Hol.Physical

/-- The abelian obstruction is needed only after rescaling to zero budget.
No torsion, injectivity or discreteness condition is imposed on this target. -/
theorem Close.exactly (h : Close l L M e f)
    (sum : ∀ g ∈ l, a g.a + b g.b = c g.c)
    (side : ∀ g ∈ l, ∀ j ∈ l, g.d = j.d → c g.c = c j.c → a g.a = a j.a) :
    a e.a = a f.a ∧ b e.b = b f.b ∧ c e.c = c f.c := by
  have rule : Rules l dots L a b c (fun _ y => y = 0) := by
    refine ⟨rfl,fun h _ => h,?_,?_,?_,?_⟩
    · intros; grind
    · intro m x hx k; rw [hx,zsmul_zero]
    · intro g hg
      change a g.a + b g.b - c g.c = 0
      have := sum _ hg
      grind
    intro g hg j hj same _ eq
    change c g.c - c j.c = 0 at eq
    change a g.a - a j.a = 0
    have := side _ hg _ hj same (by grind)
    grind
  have X : a e.a - a f.a = 0 := h.1 a b c _ rule
  have Y : b e.b - b f.b = 0 := h.2.1 a b c _ rule
  have Z : c e.c - c f.c = 0 := h.2.2 a b c _ rule
  grind

/-- A flat chart on the first three roles yields additive coordinates. When
the fourth role and last coordinate recover the first one, the physical ratio
must still oscillate even on a single triple of coordinate values. -/
theorem flat (law : NoCode V K) (bar : Barrier V K) (cage : Cages V K)
    (cp : Supremum K) (D A : Nat) (hd : 0 < D) (ha : 0 < A) :
    ∃ J : Nat, 0 < J ∧ ∃ ε : K, 0 < ε ∧
      ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K}
        {G : Type} [IntModule G] {a b c : V → G},
        J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
        ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
        (∀ i ∈ s, Box (A:K) (x i)) → (∀ g ∈ t, a g.a + b g.b = c g.c) →
        (∀ g ∈ t, ∀ j ∈ t, g.d = j.d → c g.c = c j.c → a g.a = a j.a) →
        ∃ e ∈ t, ∃ f ∈ t, a e.a = a f.a ∧ b e.b = b f.b ∧ c e.c = c f.c ∧
          ¬ Box ε (ratio dots x e - ratio dots x f) := by
  obtain ⟨J,P,hJ,_,lift⟩ := concentrate law bar cp D A hd ha
  obtain ⟨M,solve⟩ := lift (fun _ => 0)
  obtain ⟨k,_,ban⟩ := cage.diffuse bar cp D (P+1) hd (by omega)
  obtain ⟨ε,ep,m⟩ := ban (A:K) (OrderedRing.pos_natCast_of_pos _ ha)
  refine ⟨max J k,by omega,ε,ep,?_⟩
  intro s t x y Z G inst a b c sz den gr thin sh gap bd row side
  obtain ⟨S,hS,dense,ok⟩ := solve (by omega) den gr thin sh gap bd
  have sp : 0 < s.length := by omega
  have sn : 0 < S.length := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos sp) dense)
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos sn)
  have low := m (by omega) den gr thin sh gap bd (ratio dots x f)
  apply Classical.byContradiction
  intro no
  have high : S.length ≤ count t (fun e => Box ε (ratio dots x e - ratio dots x f)) := by
    apply (hS.nodup gr.nd).length_le_of_subset (l₂:=select t _)
    intro e he
    obtain ⟨ha,hb,hc⟩ := (ok _ he _ hf).exactly row side
    exact selected.mpr ⟨hS.subset he,by
      apply Classical.byContradiction
      intro bad
      exact no ⟨_,hS.subset he,_,hS.subset hf,ha,hb,hc,bad⟩⟩
  have up := Nat.le_trans (Nat.mul_le_mul_left (P+1) high)
    (Nat.le_trans low (sides gr).2.2)
  rw [Nat.add_mul,Nat.one_mul] at up
  omega

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.flat

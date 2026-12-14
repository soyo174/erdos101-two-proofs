import AbelExclude101

/-! The code in the free group modulo the actual row lattice.
No rationalization: equality produces a signed integral trade with
unit (not merely nonzero) imbalance. -/
namespace Array101.Abel.Lattice
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 800000
variable {E V : Type} {t : List E} {r : Row V E}

abbrev Slot (V : Type) := Fin 3 × V
abbrev Vector (V : Type) := Slot V → Int

def unit (i : Fin 3) (v : V) : Vector V := fun z => if z = (i,v) then 1 else 0

def row (r : Row V E) (e : E) : Vector V :=
  fun z => unit 0 (r.A e) z + unit 1 (r.B e) z - unit 2 (r.C e) z

def Span (t : List E) (r : Row V E) (x : Vector V) :=
  ∃ w : List (E × Int), (∀ v ∈ w, v.1 ∈ t) ∧
    ∀ z, (w.map (fun v => v.2 * row r v.1 z)).sum = x z

variable {x y z : Vector V}

theorem Span.zero (t : List E) (r : Row V E) : Span t r (fun _ => 0) :=
  ⟨[],by simp,by simp⟩

theorem Span.row (r : Row V E) {e : E} (h : e ∈ t) : Span t r (Lattice.row r e) :=
  ⟨[(e,1)],by simpa using h,by simp⟩

theorem Span.plus (h : Span t r x) (k : Span t r y) : Span t r (fun z => x z+y z) := by
  obtain ⟨u,hu,m⟩ := h
  obtain ⟨v,hv,n⟩ := k
  refine ⟨u++v,fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a),?_⟩
  intro i
  rw [List.map_append,List.sum_append,m,n]

theorem Span.scale (h : Span t r x) (k : Int) : Span t r (fun z => k*x z) := by
  obtain ⟨w,hw,m⟩ := h
  refine ⟨w.map (fun a => (a.1,k*a.2)),?_,?_⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    grind
  intro i
  dsimp only
  rw [← m]
  clear m hw
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc] at *
    grind

def congruence (t : List E) (r : Row V E) : Setoid (Vector V) where
  r x y := Span t r (fun z => x z-y z)
  iseqv := {
    refl := fun a => by simpa using Span.zero t r
    symm := fun {a b} h => by
      change Span t r (fun i => a i - b i) at h
      exact (show (fun i => (-1:Int)*(a i-b i)) = (fun i => b i-a i) by
        funext; omega) ▸ h.scale (-1)
    trans := fun {a b c} u v => by
      change Span t r (fun i => a i-b i) at u
      change Span t r (fun i => b i-c i) at v
      rw [show (fun i => a i-c i) = (fun i => a i-b i + (b i-c i)) by funext; omega]
      exact u.plus v
  }

abbrev Target (t : List E) (r : Row V E) := Quotient (congruence t r)
def code (t : List E) (r : Row V E) (x : Vector V) : Target t r :=
  Quotient.mk (congruence t r) x

theorem iff_span : code t r x = code t r y ↔ Span t r (fun i => x i-y i) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def join (x y : Target t r) : Target t r :=
  Quotient.lift₂ (fun a b => code t r (fun i => a i + b i)) (by
    intro a b c d h k
    change Span t r (fun i => a i-c i) at h
    change Span t r (fun i => b i-d i) at k
    apply iff_span.mpr
    rw [show (fun i => a i+b i-(c i+d i)) = (fun i => a i-c i+(b i-d i)) by
      funext; omega]
    exact h.plus k) x y

def mul (n : Int) (x : Target t r) : Target t r :=
  Quotient.lift (fun a => code t r (fun i => n*a i)) (by
    intro a b h
    change Span t r (fun i => a i-b i) at h
    apply iff_span.mpr
    simp only [←Int.mul_sub]
    exact h.scale n) x

instance (t : List E) (r : Row V E) : IntModule (Target t r) where
  zero := code t r (fun _ => 0)
  add := join
  neg := mul (-1)
  sub x y := join x (mul (-1) y)
  zsmul := ⟨mul⟩
  nsmul := ⟨fun k => mul (k:Int)⟩
  add_zero x := Quotient.inductionOn x (fun a => by
    change code t r (fun i => a i+0) = code t r a
    simp)
  add_comm x y := Quotient.inductionOn₂ x y (fun a b => by
    change code t r (fun i => a i+b i) = code t r (fun i => b i+a i)
    exact congrArg _ (funext fun i => Int.add_comm _ _))
  add_assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => by
    change code t r (fun i => a i+b i+c i) = code t r (fun i => a i+(b i+c i))
    exact congrArg _ (funext fun i => Int.add_assoc _ _ _))
  neg_add_cancel x := Quotient.inductionOn x (fun a => by
    change code t r (fun i => (-1)*a i+a i) = code t r (fun _ => 0)
    exact congrArg _ (by funext; omega))
  sub_eq_add_neg _ _ := rfl
  zero_zsmul x := Quotient.inductionOn x (fun a => by
    change code t r (fun i => 0*a i) = code t r (fun _ => 0)
    simp)
  one_zsmul x := Quotient.inductionOn x (fun a => by
    change code t r (fun i => 1*a i) = code t r a
    simp)
  add_zsmul n m x := Quotient.inductionOn x (fun a => by
    change code t r (fun i => (n+m)*a i) = code t r (fun i => n*a i+m*a i)
    exact congrArg _ (funext fun i => Int.add_mul _ _ _))
  zsmul_natCast_eq_nsmul _ _ := rfl

def name (t : List E) (r : Row V E) (i : Fin 3) (v : V) := code t r (unit i v)

theorem relation (r : Row V E) {e : E} (he : e ∈ t) :
    name t r 0 (r.A e) + name t r 1 (r.B e) = name t r 2 (r.C e) :=
  (iff_span (x:=fun z => unit 0 (r.A e) z + unit 1 (r.B e) z)
    (y:=unit 2 (r.C e))).mpr (Span.row r he)

end
end Array101.Abel.Lattice

#print axioms Array101.Abel.Lattice.relation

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

open Array101.Abel.Lattice

def Exchange (t : List E) (r : Row V E) (i j : V) :=
  Span t r (fun z => unit 2 i z-unit 2 j z)

def Conflict (t : List E) (r : Row V E) :=
  ∃ e ∈ t, ∃ f ∈ t, r.C e ≠ r.C f ∧ Exchange t r (r.C e) (r.C f)

theorem forced (law : NoCode V K) (hd : 0 < d) :
    ∃ M, ∀ {s : List V} {l : List (CapAD101.Quad V)} {x y : V → K} {Z},
      M < s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      Shines l x y Z → Gap dots l x →
      s.length*s.length ≤ d*l.length → Conflict l dots := by
  obtain ⟨M,m⟩ := law d hd
  refine ⟨M,?_⟩
  intro s l x y Z big fr thin sh gap rich
  apply Classical.byContradiction
  intro avoid
  apply Nat.not_lt_of_ge rich
  apply m (a:=name l dots 0) (b:=name l dots 1) (c:=name l dots 2)
    big fr thin sh gap (fun _ he => relation dots he)
  intro e he f hf h
  apply Classical.byContradiction
  intro ne
  exact avoid ⟨e,he,f,hf,ne,iff_span.mp h⟩

end
end Array101.Abel

#print axioms Array101.Abel.forced
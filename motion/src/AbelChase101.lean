import AbelDebt101
namespace Array101.Abel.Chase
open Lean.Grind Classical Aperture101
open Lean.Grind.IntModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
open Array101.Abel.Monochrome
open Array101.Abel.Lattice (Vector Slot unit row eval eval_sub eval_add eval_scaled eval_zero eval_unit)
noncomputable section
set_option maxHeartbeats 1100000
variable {E V G : Type} [IntModule G] {s : List V} {t : List E} {r : Row V E}
  {a b c : V → G} {x y z : Vector V}

def delta (i : Fin 3) (u v : V) : Vector V := fun z => unit i u z - unit i v z

/-- A closure by integer linear arithmetic and one star-cancellation rule.
The derivations use only marks in the prescribed chart. -/
inductive Forced (t : List E) (r : Row V E) : Vector V → Prop where
  | nil : Forced t r (fun _ => 0)
  | edge (e : E) (h : e ∈ t) : Forced t r (row r e)
  | plus {x y : Vector V} (h : Forced t r x) (k : Forced t r y) :
      Forced t r (fun i => x i + y i)
  | scale {x : Vector V} (h : Forced t r x) (k : Int) :
      Forced t r (fun i => k*x i)
  | star {e f : E} (h : e ∈ t) (k : f ∈ t) (same : r.D e = r.D f)
      (rel : Forced t r (delta 2 (r.C e) (r.C f))) :
      Forced t r (delta 0 (r.A e) (r.A f))

def congruence (t : List E) (r : Row V E) : Setoid (Vector V) where
  r x y := Forced t r (fun z => x z-y z)
  iseqv := {
    refl := fun a => by simpa using (Forced.nil (t:=t) (r:=r))
    symm := fun {a b} h => by
      change Forced t r (fun i => a i - b i) at h
      exact (show (fun i => (-1:Int)*(a i-b i)) = (fun i => b i-a i) by
        funext; omega) ▸ h.scale (-1)
    trans := fun {a b c} u v => by
      change Forced t r (fun i => a i-b i) at u
      change Forced t r (fun i => b i-c i) at v
      rw [show (fun i => a i-c i) = (fun i => a i-b i + (b i-c i)) by funext; omega]
      exact u.plus v
  }

abbrev Target (t : List E) (r : Row V E) := Quotient (congruence t r)
def code (t : List E) (r : Row V E) (x : Vector V) : Target t r :=
  Quotient.mk (congruence t r) x

theorem iff_span : code t r x = code t r y ↔ Forced t r (fun i => x i-y i) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def join (x y : Target t r) : Target t r :=
  Quotient.lift₂ (fun a b => code t r (fun i => a i + b i)) (by
    intro a b c d h k
    change Forced t r (fun i => a i-c i) at h
    change Forced t r (fun i => b i-d i) at k
    apply iff_span.mpr
    rw [show (fun i => a i+b i-(c i+d i)) = (fun i => a i-c i+(b i-d i)) by
      funext; omega]
    exact h.plus k) x y

def mul (n : Int) (x : Target t r) : Target t r :=
  Quotient.lift (fun a => code t r (fun i => n*a i)) (by
    intro a b h
    change Forced t r (fun i => a i-b i) at h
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
    (y:=unit 2 (r.C e))).mpr (Forced.edge e he)

theorem cancel {e f : E} (he : e ∈ t) (hf : f ∈ t)
    (c : name t r 2 (r.C e) = name t r 2 (r.C f)) (d : r.D e = r.D f) :
    name t r 0 (r.A e) = name t r 0 (r.A f) :=
  iff_span.mpr (Forced.star he hf d (iff_span.mp c))

theorem prove (nd : s.Nodup) (g : Ground r s t)
    (add : ∀ e ∈ t, a (r.A e) + b (r.B e) = c (r.C e))
    (leave : ∀ e ∈ t, ∀ f ∈ t, c (r.C e)=c (r.C f) → r.D e=r.D f → a (r.A e)=a (r.A f))
    (i : Fin 3) (u v : V) (hu : u ∈ s) (hv : v ∈ s) (ok : Forced t r (delta i u v)) :
    (if i = 0 then a u else if i = 1 then b u else c u) =
    (if i = 0 then a v else if i = 1 then b v else c v) := by
  let L := box ([0,1,2] : List (Fin 3)) s
  have n : L.Nodup := cleanBox (by decide) nd
  let f := fun z : Lattice.Slot V => if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else c z.2
  have E (k : Fin 3) (v : V) (hv : v ∈ s) :
      eval L f (unit k v) = f (k,v) := by
    have hk : k ∈ ([0,1,2] : List (Fin 3)) := by
      have h : ∀ j : Fin 3, j ∈ ([0,1,2] : List (Fin 3)) := by decide
      exact h k
    rw [eval_unit _ _ _ _ n,if_pos (mem_box.mpr ⟨hk,hv⟩)]
  have valid : ∀ z, Forced t r z → eval L f z = 0 := by
    intro z hz
    induction hz with
    | nil => exact eval_zero L f
    | edge e he =>
      obtain ⟨m,n,k,_⟩ := g _ he
      unfold row
      rw [eval_sub,eval_add,E _ _ m,E _ _ n,E _ _ k]
      change a (r.A e) + b (r.B e) - c (r.C e) = 0
      rw [add _ he]
      grind
    | plus h k u v => rw [eval_add,u,v,add_zero]
    | scale h k u => rw [eval_scaled,u,zsmul_zero]
    | @star e p he hp same _ ih =>
      unfold delta at *
      rw [eval_sub,E _ _ (g _ he).2.2.1,E _ _ (g _ hp).2.2.1] at ih
      rw [eval_sub,E _ _ (g _ he).1,E _ _ (g _ hp).1]
      change c (r.C e) - c (r.C p) = 0 at ih
      change a (r.A e) - a (r.A p) = 0
      rw [leave _ he _ hp (by grind) same]
      grind
  have h := valid _ ok
  unfold delta at h
  rw [eval_sub,E _ _ hu,E _ _ hv] at h
  change f (i,u) = f (i,v)
  grind

def bundled (t u : List E) (r : Row V E) :=
  ∀ e ∈ u, ∀ f ∈ u,
    Forced t r (delta 0 (r.A e) (r.A f)) ∧
    Forced t r (delta 1 (r.B e) (r.B f)) ∧
    Forced t r (delta 2 (r.C e) (r.C f))

open CapVal101 CapViewAD101
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {l u : List (Quad V)}

theorem bundled.read (h : bundled l u dots) (sub : u.Sublist l) (nd : s.Nodup)
    (g : Ground dots s l) (add : ∀ e ∈ l, a e.a+b e.b=c e.c) (leave : exitTest l a c) :
    monochrome u a b c := by
  intro e he f hf
  obtain ⟨j,k,m⟩ := h _ he _ hf
  obtain ⟨p,q,r,_⟩ := g _ (sub.subset he)
  obtain ⟨v,w,z,_⟩ := g _ (sub.subset hf)
  exact ⟨prove nd g add leave 0 _ _ p v j,prove nd g add leave 1 _ _ q w k,
    prove nd g add leave 2 _ _ r z m⟩

def Rigid (V K : Type) [Field K] [LE K] (D A M J : Nat) : Prop :=
  ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    M ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
    ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
    (∀ i∈s,Box (A:K) (x i)) →
    ∃ F : List (Quad V), F.Sublist t ∧ s.length^2 ≤ J*F.length ∧ bundled t F dots ∧
      ∀ {G : Type} [IntModule G] (a b c : V → G),
        (∀ e ∈ t, a e.a+b e.b=c e.c) → exitTest t a c → monochrome F a b c

/-- A single positive-density subset that is monochrome in every target.
The finite additive derivations themselves are part of the conclusion. -/
theorem uniform (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (hd : 0 < D) (ha : 0 < A) :
    ∃ M J : Nat, 0 < M ∧ 0 < J ∧ Rigid V K D A M J := by
  obtain ⟨M,J,hM,hJ,take⟩ := collapse law bar cp D A hd ha
  refine ⟨M,J,hM,hJ,?_⟩
  intro s t x y Z size dense fr thin sh gap bx
  obtain ⟨F,sub,big,one⟩ := take (a:=name t dots 0) (b:=name t dots 1) (c:=name t dots 2)
    size dense fr thin sh gap bx (fun _ h => relation dots h) (fun _ h _ j => cancel h j)
  have union : bundled t F dots := by
    intro e he f hf
    obtain ⟨u,v,w⟩ := one _ he _ hf
    exact ⟨iff_span.mp u,iff_span.mp v,iff_span.mp w⟩
  exact ⟨F,sub,big,union,fun _ _ _ a b => union.read sub fr.nv fr.g.vertices a b⟩

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.prove
#print axioms Array101.Abel.Chase.uniform
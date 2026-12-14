import PalmSnap101

/-! A uniform avoidance statement for angular charts. A collision estimate
on exact label assignments is enough for arbitrary approximate assignments.
There is no norm or conditioning assumption on the height coordinates. -/
namespace Array101.Abel.Palette
open Lean.Grind Classical Array101.Hol Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {P : Task K}
  {s : List V} {t : List (Quad V)} {x y θ : V → K} {Z : Quad V → K × K}
  {e f : Quad V} {ε η R : K}

def holds (P : Task K) (δ : K) (x : V → K) (e : Quad V) :=
  P δ (x e.a) (x e.b) (x e.c) (x e.d)

def Pressure (V : Type) (P : Task K) :=
  ∀ D A : Nat, 0 < D → 0 < A → ∃ J : Nat, 0 < J ∧ ∃ ε : K, 0 < ε ∧
    ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
      J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
      ThinLines s (point x y) → Shines t x y Z → Gap dots t x → (∀ i ∈ s, Box (A:K) (x i)) →
      ∀ θ : V → K, (∀ e ∈ t, Focus P (θ e.a) (θ e.b) (θ e.c) (θ e.d)) →
      ∃ e ∈ t, ∃ f ∈ t, θ e.a = θ f.a ∧ θ e.b = θ f.b ∧ θ e.c = θ f.c ∧
        ¬ Box ε (ratio dots x e - ratio dots x f)

def Avoid (V : Type) (P : Task K) :=
  ∀ D A : Nat, 0 < D → 0 < A → ∃ m : Nat, ∃ δ : K, 0 < δ ∧
    ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
      m ≤ s.length → FrameGraph s t (point x y) → ThinLines s (point x y) →
      Shines t x y Z → Gap dots t x → (∀ i ∈ s, Box (A:K) (x i)) →
      ∀ ξ : K, 0 < ξ → ξ ≤ δ → D*count t (holds P ξ x) < s.length*s.length

private theorem regular (cp : Supremum K) (ep : 0 < ε) (R : K) :
    ∃ η : K, 0 < η ∧
    ∀ {s : List V} {t : List (Quad V)} {x θ : V → K}, Ground dots s t →
      Gap dots t x → (∀ i ∈ s, Box R (x i)) → (∀ i ∈ s, Box η (x i - θ i)) →
      ∀ e ∈ t, ∀ f ∈ t, θ e.a = θ f.a → θ e.b = θ f.b → θ e.c = θ f.c →
        Box ε (ratio dots x e - ratio dots x f) := by
  obtain ⟨N,np,h⟩ := Burst.precision cp R ep
  have n : 0 < (N:K) := OrderedRing.pos_natCast_of_pos _ np
  let d : K := 2*N
  have pd : 0 < d := OrderedRing.mul_pos (by grind) n
  have inv : 0 < d⁻¹ := by
    have eq := Field.mul_inv_cancel (show d ≠ 0 by grind)
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left (show d⁻¹ ≤ 0 by grind) (show 0 ≤ d by grind)
    grind
  refine ⟨d⁻¹,inv,?_⟩
  intro s t x θ gr gap bx near e he f hf ae be ce
  have close (i j : V) (hi : i∈s) (hj : j∈s) (eq : θ i=θ j) :
      Box 1 ((N:K)*(x i-x j)) := by
    have a := near _ hi
    have b := near _ hj
    have p : (N:K)*(-d⁻¹-d⁻¹) ≤ (N:K)*(x i-x j) :=
      OrderedRing.mul_le_mul_of_nonneg_left (by unfold Box at a b; grind) (by grind)
    have q : (N:K)*(x i-x j) ≤ (N:K)*(d⁻¹+d⁻¹) :=
      OrderedRing.mul_le_mul_of_nonneg_left (by unfold Box at a b; grind) (by grind)
    have hi := Field.mul_inv_cancel (show d ≠ 0 by grind)
    unfold Box d at *
    grind
  obtain ⟨a,b,c,_⟩ := gr _ he
  obtain ⟨r,s',u,_⟩ := gr _ hf
  have A := close _ _ a r ae
  have B := close _ _ b s' be
  have C := close _ _ c u ce
  have ax := bx _ a
  have bx' := bx _ b
  have cx := bx _ c
  have ge : x e.a+1 ≤ x e.b := (gap _ he _ he).1
  have gf : x f.a+1 ≤ x f.b := (gap _ hf _ hf).1
  change Box ε ((x e.c-x e.a)/(x e.b-x e.a)-(x f.c-x f.a)/(x f.b-x f.a))
  change Box 1 ((N:K)*(x e.a-x f.a)) at A
  change Box 1 ((N:K)*(x e.b-x f.b)) at B
  change Box 1 ((N:K)*(x e.c-x f.c)) at C
  change Box R (x e.a) at ax
  change Box R (x e.b) at bx'
  change Box R (x e.c) at cx
  unfold Box at A B C ax bx' cx
  apply Burst.ratio_spread n h (by grind) (by grind) <;> unfold Box <;> grind

/-- Even if the full family is sparse, its portion approaching a structured
chart cannot have a fixed positive quadratic density. -/
theorem Pressure.avoid (pr : Pressure V P) (cage : Cages V K) (cp : Supremum K) :
    Avoid V P := by
  intro D A hd ha
  obtain ⟨J,_,ε,ep,ban⟩ := pr (6144*D) A (by omega) ha
  have rp : 0 < (A:K) := OrderedRing.pos_natCast_of_pos _ ha
  obtain ⟨η,hη,ok⟩ := regular (V:=V) cp ep (A:K)
  let m := J+24*D*J+16
  obtain ⟨δ,dp,snap'⟩ := snap (V:=V) cp (16*m) P (A:K) rp hη
  refine ⟨m,δ,dp,?_⟩
  intro s t x y Z sz gr thin sh gap bd ξ xp ex
  let T := select t (holds P ξ x)
  have sub : T.Sublist t := List.filter_sublist
  have g := gr.restrict (List.Sublist.refl _) sub (fun _ h => gr.g.vertices _ (sub.subset h))
  apply Nat.lt_of_not_ge
  intro den
  have many : s.length^2 ≤ D*T.length := by rw [Nat.pow_two]; exact den
  have m0 : 16 ≤ m := by unfold m;omega
  obtain ⟨u,l,us,lt,g',thin',hi,lo,big⟩ := cage.pick (Z:=Z) g thin
    (fun _ h => sh _ (sub.subset h)) many m0 sz
  have m1 : J ≤ u.length := by
    apply Nat.le_of_not_gt
    intro low
    have a : u.length < m := by unfold m; omega
    have b : 24*D*u.length < m := by
      have := Nat.mul_le_mul_left (24*D) (Nat.le_of_lt low)
      unfold m;omega
    have c := Nat.mul_lt_mul_of_lt_of_le b (Nat.le_of_lt a) (by omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at c
    omega
  have sh' : Shines l x y Z := fun _ h => sh _ (sub.subset (lt.subset h))
  have sep : Gap dots l x :=
    fun _ h _ m => gap _ (sub.subset (lt.subset h)) _ (sub.subset (lt.subset m))
  have ubox : ∀ i ∈ u, Box (A:K) (x i) := fun _ h => bd _ (us.subset h)
  have gd : Ground dots u l := fun _ h => g'.g.vertices _ h
  obtain ⟨θ,w,chart⟩ := snap' hi gd ubox xp ex (fun _ h => (select_in (lt.subset h)).2)
  obtain ⟨e,he,f,hf,a,b,c,no⟩ := ban m1 (by rw [← Nat.pow_two];exact big)
    g' thin' sh' sep ubox θ chart
  exact no (ok gd sep ubox w e he f hf a b c)

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.Pressure.avoid

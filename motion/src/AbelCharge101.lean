import AbelChase101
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

/-- The error gauge is entirely arbitrary. All marks have error ≤1 in
these units. A common D-site transports C differences to A with loss L. -/
structure Rules (t : List E) (r : Row V E) (L : Nat → Nat) (a b c : V → G)
    (p : Nat → G → Prop) : Prop where
  clean : p 0 0
  grow : ∀ {m n x}, p m x → m ≤ n → p n x
  combine : ∀ {m n x y}, p m x → p n y → p (m+n) (x+y)
  scale : ∀ {m x}, p m x → ∀ k : Int, p (k.natAbs*m) (k • x)
  row : ∀ e ∈ t, p 1 (a (r.A e) + b (r.B e) - c (r.C e))
  side : ∀ e ∈ t, ∀ f ∈ t, r.D e = r.D f →
    ∀ n, p n (c (r.C e) - c (r.C f)) → p (L n) (a (r.A e) - a (r.A f))

omit [IntModule G] in
def atRole (a b c : V → G) (i : Fin 3) (u : V) :=
  if i = 0 then a u else if i = 1 then b u else c u

/-- A quantitative certificate simultaneously valid in every abelian
group and compatible gauge. -/
def Near (t : List E) (r : Row V E) (L : Nat → Nat) (i : Fin 3) (u v : V) (n : Nat) : Prop :=
  ∀ {G : Type} [IntModule G] (a b c : V → G) (p : Nat → G → Prop),
    Rules t r L a b c p → p n (atRole a b c i u - atRole a b c i v)

theorem Near.grow (h : Near t r L i u v m) (le : m ≤ n) : Near t r L i u v n :=
  fun a b c p ok => ok.grow (h a b c p ok) le

theorem Near.refl (t : List E) (r : Row V E) (L : Nat → Nat) (i : Fin 3) (u : V) (n : Nat) :
    Near t r L i u u n := by
  intro G inst a b c p ok
  rw [show atRole a b c i u - atRole a b c i u = 0 by grind]
  exact ok.grow ok.clean (Nat.zero_le _)

theorem Rules.sub {a b c : V → G} (ok : Rules t r L a b c p)
    {x y : G} (hx : p m x) (hy : p n y) : p (m+n) (x-y) := by
  have h := ok.scale hy (-1)
  rw [show (-1:Int).natAbs = 1 by decide,Nat.one_mul,
    show (-1:Int) • y = -y by grind] at h
  rw [sub_eq_add_neg]
  exact ok.combine hx h

theorem Near.flip (h : Near t r L i u v m) : Near t r L i v u m := by
  intro G inst a b c p ok
  have q := ok.sub ok.clean (h a b c p ok)
  rw [Nat.zero_add,show 0-(atRole a b c i u-atRole a b c i v) =
      atRole a b c i v-atRole a b c i u by grind] at q
  exact q

theorem Near.join (h : Near t r L i u v m) (k : Near t r L i v w n) :
    Near t r L i u w (m+n) := by
  intro G inst a b c p ok
  have q := ok.combine (h a b c p ok) (k a b c p ok)
  rw [show atRole a b c i u-atRole a b c i v+(atRole a b c i v-atRole a b c i w) =
    atRole a b c i u-atRole a b c i w by grind] at q
  exact q

theorem Near.lift {l : List E} (h : Near t r L i u v m) (sub : t ⊆ l) :
    Near l r L i u v m :=
  fun a b c p ok => h a b c p {ok with
    row := fun e he => ok.row e (sub he)
    side := fun e he f hf => ok.side e (sub he) f (sub hf)}

/-- Every algebraic implication has a cost, uniform in the target. -/
theorem charge (L : Nat → Nat) (nd : s.Nodup) (g : Ground r s t)
    (hu : u ∈ s) (hv : v ∈ s) (ok : Forced t r (delta i u v)) :
    ∃ n, Near t r L i u v n := by
  let U := box ([0,1,2] : List (Fin 3)) s
  have n : U.Nodup := cleanBox (by decide) nd
  have E {H : Type} [IntModule H] (f : Lattice.Slot V → H) (k : Fin 3) (v : V) (hv : v ∈ s) :
      eval U f (unit k v) = f (k,v) := by
    have hk : k ∈ ([0,1,2] : List (Fin 3)) := by
      have h : ∀ j : Fin 3, j ∈ ([0,1,2] : List (Fin 3)) := by decide
      exact h k
    rw [eval_unit _ _ _ _ n,if_pos (mem_box.mpr ⟨hk,hv⟩)]
  have valid : ∀ z, Forced t r z → ∃ m : Nat, ∀ {G : Type} [IntModule G]
      (a b c : V → G) (p : Nat → G → Prop), Rules t r L a b c p →
        p m (eval U (fun z => atRole a b c z.1 z.2) z) := by
    intro z hz
    induction hz with
    | nil =>
      refine ⟨0,?_⟩
      intro G i a b c p ok
      rw [eval_zero]
      exact ok.clean
    | edge e he =>
      obtain ⟨m,n,k,_⟩ := g _ he
      refine ⟨1,?_⟩
      intro G i a b c p ok
      unfold row
      rw [eval_sub,eval_add,E _ _ _ m,E _ _ _ n,E _ _ _ k]
      exact ok.row _ he
    | plus _ _ u v =>
      obtain ⟨m,h⟩ := u
      obtain ⟨n,j⟩ := v
      refine ⟨m+n,?_⟩
      intro G i a b c p ok
      rw [eval_add]
      exact ok.combine (h a b c p ok) (j a b c p ok)
    | scale _ k u =>
      obtain ⟨m,h⟩ := u
      refine ⟨k.natAbs*m,?_⟩
      intro G i a b c p ok
      rw [eval_scaled]
      exact ok.scale (h a b c p ok) k
    | @star e f he hf same _ ih =>
      obtain ⟨m,h⟩ := ih
      refine ⟨L m,?_⟩
      intro G j a b c p ok
      have q := h a b c p ok
      unfold delta at q ⊢
      rw [eval_sub,E _ _ _ (g _ he).2.2.1,E _ _ _ (g _ hf).2.2.1] at q
      rw [eval_sub,E _ _ _ (g _ he).1,E _ _ _ (g _ hf).1]
      exact ok.side _ he _ hf same _ q
  obtain ⟨m,h⟩ := valid _ ok
  refine ⟨m,?_⟩
  intro G j a b c p ok
  have q := h a b c p ok
  unfold delta at q
  rw [eval_sub,E _ _ _ hu,E _ _ _ hv] at q
  exact q

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.charge
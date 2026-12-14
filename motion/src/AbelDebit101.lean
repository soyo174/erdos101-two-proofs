import AbelRates101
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

def Watched (t : List (Quad V)) (L : Nat → Nat) (M : Nat) (bad : List (V×V)) :=
  ∀ e ∈ t, ∀ f ∈ t,
    Near t dots L 0 e.a f.a M → Near t dots L 1 e.b f.b M → Near t dots L 2 e.c f.c M →
    (e.a,f.a) ∈ bad ∧ (e.b,f.b) ∈ bad ∧ (e.c,f.c) ∈ bad

def Chargeable (V K : Type) [Field K] [LE K] (D A J M : Nat) (L : Nat → Nat) :=
  ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
    ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
    (∀ i∈s,Box (A:K) (x i)) →
    ∀ bad, Watched t L M bad → s.length*s.length < J*bad.length

theorem chargeable (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (hd : 0<D) (ha : 0<A) :
    ∃ J:Nat, 0<J ∧ ∀ L:Nat → Nat, ∃ M:Nat, Chargeable V K D A J M L := by
  let B := tax A (8*D) (2*D)
  obtain ⟨k,go⟩ := oscillate law bar cp (show 0<B by unfold B tax;omega)
  have pa : 0 < (A:K) := by
    cases A
    · contradiction
    · grind
  obtain ⟨ε,ep,fail⟩ := go (B*(k+1)) (A:K) pa
  obtain ⟨N,hn,pay⟩ := precision cp (A:K) ep
  let R := 2*reach (2*D) k
  let C := cap A (8*D) N R
  let J := 1+256*(2*D)*(k+1)+4*D*C
  refine ⟨J,by unfold J;omega,?_⟩
  intro L
  obtain ⟨M,Km⟩ := universal (B*(k+1)) L
  refine ⟨M,?_⟩
  intro s t x y Z large many frame thin sh gap bnd bad watch
  apply Nat.lt_of_not_ge
  intro rare
  have budget : 4*D*(bad.length*cap A (8*D) N R)≤s.length*s.length := by
    rw [Nat.mul_comm _ (cap A (8*D) N R),←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 4*D*C≤J by unfold J;omega)) rare
  obtain ⟨P,w,big⟩ := Burst.restrict hd ha hn frame sh gap bnd many _ budget
  have ar : Arena s t x y Z A (8*D) := ⟨frame,sh,gap,bnd,ha,by omega⟩
  obtain ⟨u,Q,us,qp,g,v,sz,den,bd,d⟩ := localize ar thin w.1 w.2.1
    (by omega : 0<2*D) (show 256*(2*D)*(k+1)≤s.length by unfold J at large;omega) big
  have qt := (qp.trans w.1).subset
  let col := indexCode u Q dots
  apply fail (Z:=Z) (a:=col 0) (b:=col 1) (c:=col 2) sz den bd g v
    (fun _ h => sh _ (qt h)) (fun _ h _ j => gap _ (qt h) _ (qt j))
    (fun _ h => bnd _ (us.subset h)) (fun e h => legal u dots h) (fun _ h _ j => out h j)
  intro e he f hf a b c
  have ground : Ground dots u Q := g.g.vertices
  have sq := Nat.le_trans (Hol.Physical.sides g).2.2 (Nat.pow_le_pow_left bd 2)
  have lift (i : Fin 3) (k m : V) (hk : k∈u) (hm : m∈u)
      (eq : col i k=col i m) : Near t dots L i k m M := by
    exact Near.lift (Km bd sq ground i k m hk hm eq) qt
  have ve := ground _ he
  have vf := ground _ hf
  obtain ⟨ja,jb,jc⟩ := watch _ (qt he) _ (qt hf)
    (lift 0 _ _ ve.1 vf.1 a) (lift 1 _ _ ve.2.1 vf.2.1 b) (lift 2 _ _ ve.2.2.1 vf.2.2.1 c)
  have eq := w.2.2 e (qp.subset he) f (qt hf) (d e he f hf)
  have da := Burst.lower hn (eq _ _ ja (.inl rfl) (.inl rfl))
  have db := Burst.lower hn (eq _ _ jb (.inr (.inl rfl)) (.inr (.inl rfl)))
  have dc := Burst.lower hn (eq _ _ jc (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl))))
  have a0 : Box (A:K) (x e.a) := bnd _ (us.subset ve.1)
  have b0 : Box (A:K) (x e.b) := bnd _ (us.subset ve.2.1)
  have c0 : Box (A:K) (x e.c) := bnd _ (us.subset ve.2.2.1)
  have ge : x e.a+1≤x e.b := (gap _ (qt he) _ (qt he)).1
  have gf : x f.a+1≤x f.b := (gap _ (qt hf) _ (qt hf)).1
  have pos : (1:K)≤N := Net.cast1 hn
  clear law w fail Km go watch ground g sh frame bnd ar sq eq gap d thin v qt qp
  change Box ε ((x e.c-x e.a)/(x e.b-x e.a)-(x f.c-x f.a)/(x f.b-x f.a))
  unfold Box at da db dc a0 b0 c0
  apply ratio_spread (by grind) pay (by grind) (by grind) <;> unfold Box <;> grind
end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.chargeable
import AbelBatch101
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

def transit (X Y : E → V) (t : List E) (e : E) (v : V) :=
  ∃ j ∈ t, X j = X e ∧ Y j = v

def fare (d : Nat) := 2*d*(2*d)

theorem pivot (X Y : E → V) (sz : 0 < s.length) (nd : t.Nodup) (dense : s.length^2 ≤ d*t.length)
    (gr : ∀ e ∈ t, X e ∈ s ∧ Y e ∈ s)
    (inj : ∀ e ∈ t, ∀ f ∈ t, X e = X f → Y e = Y f → e = f) :
    ∃ S : List E, S.Sublist t ∧ s.length^2 ≤ fare d*S.length ∧
      ∀ e ∈ S, ∀ f ∈ S, ∃ j ∈ t, ∃ k ∈ t, X e = X j ∧ Y j = Y k ∧ X k = X f := by
  let P := fun e => s.length ≤ 2*d*frequency t X (X e)
  let T := select t P
  have sub : T.Sublist t := List.filter_sublist
  have g : 2*d*t.length ≤ s.length^2 + 2*d*T.length :=
    Hol.partition s t X (2*d) (fun _ h => (gr _ h).1)
  have h : s.length^2 ≤ 2*d*T.length := by
    simp only [Nat.mul_assoc] at g ⊢
    omega
  have each : ∀ e ∈ T, s.length ≤ 2*d*count s (transit X Y t e) := by
    intro e he
    refine Nat.le_trans (selected.mp he).2 (Nat.mul_le_mul_left _ ?_)
    let l := select t (fun j => X j = X e)
    have u : l.Sublist t := List.filter_sublist
    apply Abel.charge (l:=l) (m:=select s (transit X Y t e)) (f:=Y) (u.nodup nd)
    · intro j hj
      obtain ⟨m,p⟩ := selected.mp hj
      exact selected.mpr ⟨(gr _ m).2,j,m,p,rfl⟩
    intro j hj k hk eq
    obtain ⟨u,p⟩ := selected.mp hj
    obtain ⟨v,q⟩ := selected.mp hk
    exact inj _ u _ v (p.trans q.symm) eq
  obtain ⟨v,_,pay⟩ := batch s T _ sz each
  let S := select T (fun e => transit X Y t e v)
  have sl : S.Sublist T := List.filter_sublist
  refine ⟨S,sl.trans sub,?_,?_⟩
  · rw [fare,Nat.mul_assoc (2*d)]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ pay)
  intro e he f hf
  obtain ⟨_,j,hj,je,jv⟩ := selected.mp he
  obtain ⟨_,k,hk,kf,kv⟩ := selected.mp hf
  exact ⟨j,hj,k,hk,je.symm,jv.trans kv.symm,kf⟩

def Close (l : List (Quad V)) (L : Nat → Nat) (n : Nat) (e f : Quad V) :=
  Near l dots L 0 e.a f.a n ∧ Near l dots L 1 e.b f.b n ∧ Near l dots L 2 e.c f.c n

theorem Close.add {g : Quad V} (h : Close l L m e f) (u : Close l L n f g) :
    Close l L (m+n) e g :=
  ⟨Near.join h.1 u.1,Near.join h.2.1 u.2.1,Near.join h.2.2 u.2.2⟩

theorem ofAB (he : e∈l) (hf : f∈l)
    (a : Near l dots L 0 e.a f.a n) (b : Near l dots L 1 e.b f.b n) :
    Close l L (n+n+2) e f := by
  refine ⟨Near.grow a (by omega),Near.grow b (by omega),?_⟩
  intro G g x y z p rules
  have take : p (n+n+(1+1))
      (x e.a - x f.a + (y e.b-y f.b) -
        (x e.a+y e.b-z e.c-(x f.a+y f.b-z f.c))) :=
    rules.sub (rules.combine (a x y z p rules) (b x y z p rules))
      (rules.sub (rules.row _ he) (rules.row _ hf))
  change p (n+n+2) (z e.c-z f.c)
  refine Eq.mp (congrArg (p (n+n+2)) ?_) take
  grind

theorem ofAC (he : e∈l) (hf : f∈l)
    (a : Near l dots L 0 e.a f.a n) (c : Near l dots L 2 e.c f.c n) :
    Close l L (n+n+2) e f := by
  refine ⟨Near.grow a (by omega),?_,Near.grow c (by omega)⟩
  intro G g x y z p rules
  have take : p (n+n+(1+1))
      (z e.c-z f.c-(x e.a-x f.a) +
        (x e.a+y e.b-z e.c-(x f.a+y f.b-z f.c))) :=
    rules.combine (rules.sub (c x y z p rules) (a x y z p rules))
      (rules.sub (rules.row _ he) (rules.row _ hf))
  change p (n+n+2) (y e.b-y f.b)
  refine Eq.mp (congrArg (p (n+n+2)) ?_) take
  grind

theorem ofBC (he : e∈l) (hf : f∈l)
    (b : Near l dots L 1 e.b f.b n) (c : Near l dots L 2 e.c f.c n) :
    Close l L (n+n+2) e f := by
  refine ⟨?_,Near.grow b (by omega),Near.grow c (by omega)⟩
  intro G g x y z p rules
  have take : p (n+n+(1+1))
      (z e.c-z f.c-(y e.b-y f.b) +
        (x e.a+y e.b-z e.c-(x f.a+y f.b-z f.c))) :=
    rules.combine (rules.sub (c x y z p rules) (b x y z p rules))
      (rules.sub (rules.row _ he) (rules.row _ hf))
  change p (n+n+2) (x e.a-x f.a)
  refine Eq.mp (congrArg (p (n+n+2)) ?_) take
  grind

theorem assemble {X Y : Quad V → V}
    (sz : 0 < s.length) (nd : F.Nodup) (dense : s.length^2 ≤ d*F.length)
    (gr : ∀ e ∈ F, X e ∈ s ∧ Y e ∈ s)
    (inj : ∀ e ∈ F, ∀ f ∈ F, X e = X f → Y e = Y f → e = f)
    (first : ∀ e ∈ F, ∀ f ∈ F, X e = X f → Close l L n e f)
    (second : ∀ e ∈ F, ∀ f ∈ F, Y e = Y f → Close l L n e f) :
    ∃ S : List (Quad V), S.Sublist F ∧ s.length^2 ≤ fare d*S.length ∧
      ∀ e ∈ S, ∀ f ∈ S, Close l L (n+n+n) e f := by
  obtain ⟨S,sub,h,p⟩ := pivot X Y sz nd dense gr inj
  refine ⟨S,sub,h,?_⟩
  intro e he f hf
  obtain ⟨j,hj,k,hk,x,y,z⟩ := p _ he _ hf
  exact ((first _ (sub.subset he) _ hj x).add (second _ hj _ hk y)).add
    (first _ hk _ (sub.subset hf) z)

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.assemble
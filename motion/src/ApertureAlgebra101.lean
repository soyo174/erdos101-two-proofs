import ApertureAscent101
/- A common degree of transcendence for the real residues of a directed family of finite photographs. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem photographed {x y : V→K} {Z : Quad V→K×K} {W : List (Quad V)}
    {B D k : Nat} {z : Quad V} {u : Quad V→Nat→List V} {R : Quad V→Nat→List (Quad V)}
    (a : Horizon.Atlas s t W x y Z B D u R) (ok : Horizon.runs s W B D z k) :
    Photo (u z k) (R z k) x y Z (4096*Horizon.limitSize B D) := by
  obtain ⟨⟨_,sub,_,g,_⟩,_,_,_,p,hp,m,pin,_⟩ := a.rich z k ok
  refine ⟨g,fun e he=>a.arena.shines e (sub.subset he),?_,p,hp,m,pin⟩
  intro e he
  have := (order a.arena.gap (sub.subset he)).1
  grind

def Seen (A : Ultra) (S : K→Prop) (N : Nat) (l : List K) :=
  ∃ (V : Type) (s : List V) (t : List (Quad V))
    (x y : Nat→V→K) (Z : Nat→Quad V→K×K),
    A.p (fun n=>Photo s t (x n) (y n) (Z n) N) ∧
    Lifted (reduction A K)
      (Gen (Ground A S) (Horizon.book s t (lift A x) (lift A y) (lift₂ A Z))) l

theorem preserve {S : K→Prop} {N : Nat} {l : List K} (p : Seen A S N l) :
    ∃U:Cloud A K→Prop, Base U ∧ Lifted (reduction A K) U l ∧
      ∃b:List (Cloud A K), b.length≤2*N ∧ FiniteOver (Gen (Ground A S) b) U := by
  obtain ⟨_,_,_,_,_,_,p,lifted⟩ := p
  exact ⟨_,Gen.base _ _,lifted,rank (snap p) _⟩

/-- No sequential limit of changing polynomial certificates is used. Even
   rational normalizations with infinitesimal but nonzero denominators are
   allowed inside the germ, provided their *outputs* admit real shadows. -/
theorem algebra {S W : K→Prop} {N : Nat} (s : Base S)
    (p : ∀l:List K,(∀z∈l,W z)→Seen A S N l) : Controls S W (2*N) := by
  have u : Uniform (reduction A K) (Ground A S) W (2*N) := fun l h=>preserve (p l h)
  exact u.controls (floor A S s) s (clean A S)

theorem local_free_bound {S : K→Prop} {N : Nat} {l : List K} (s : Base S)
    (p : Seen A S N l) (h : Free S l) : l.length≤2*N := by
  obtain ⟨U,u,lr,b,m,fe⟩ := preserve p
  have := h.bound (floor A S s) s (clean A S) u lr fe
  omega


end
end Aperture101.Germ

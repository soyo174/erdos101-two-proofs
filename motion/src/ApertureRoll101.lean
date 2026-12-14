import ApertureCarrier101
/- A free sequence of dense finite charts. The center may vary arbitrarily with n. -/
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
    {B D m k : Nat} {S : K→Prop}

structure Sheet (V K : Type) [Field K] [LE K] (B D : Nat) where
  s : List V
  t : List (Quad V)
  W : List (Quad V)
  x : V→K
  y : V→K
  Z : Quad V→K×K
  u : Quad V→Nat→List V
  F : Quad V→Nat→List (Quad V)
  all : Horizon.Atlas s t W x y Z B D u F

variable {r : Nat→Sheet V K B D} {z : Nat→Quad V}

def Ready (r : Nat→Sheet V K B D) := ∀n:Nat,n+1≤(r n).s.length

def Active (A : Ultra) (r : Nat→Sheet V K B D) (z : Nat→Quad V) :=
  A.p (fun n=>z n∈(r n).W)

def coords (p : Sheet V K B D) (z : Quad V) (k : Nat) :=
  Horizon.book (p.u z k) (p.F z k) p.x p.y p.Z

def pool (A : Ultra) (S : K→Prop) (r : Nat→Sheet V K B D) (z : Nat→Quad V)
    (k : Nat) := Scope A S (fun n=>coords (r n) (z n) k)

def fieldOf (A : Ultra) (S : K→Prop) (r : Nat→Sheet V K B D) (z : Nat→Quad V)
    (v : Cloud A K) := ∃k, 4≤k ∧ pool A S r z k v

def visible (A : Ultra) (S : K→Prop) (r : Nat→Sheet V K B D) (z : Nat→Quad V)
    (y : K) := ∃v, fieldOf A S r z v ∧ Shadow A v y

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ongoing (l : Ready r) (a : Active A r z) (h : 4≤k) :
    A.p (fun n=>Horizon.runs (r n).s (r n).W B D (z n) k) := by
  have g := A.tails (P:=fun n=>Horizon.radius B D*k≤n)
    ⟨Horizon.radius B D*k,fun _ e=>e⟩
  exact A.more (A.both a g) (fun n w=>⟨w.1,h,Nat.le_trans w.2
    (Nat.le_trans (Nat.le_succ _) (l n))⟩)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem book_more {p q:List V} {m n:List (Quad V)}
    {x y : V→K} {Z : Quad V→K×K} (c : p⊆q) (d : m⊆n) :
    Horizon.book p m x y Z ⊆ Horizon.book q n x y Z := by
  have v := (Horizon.listed (s:=q) (t:=n) (x:=x) (y:=y) (Z:=Z)
    (P:=fun z=>z∈Horizon.book q n x y Z)).mp (fun _ e=>e)
  exact fun _ h=>Horizon.listed.mpr
    ⟨fun i u=>v.1 i (c u),fun e u=>v.2 e (d u)⟩ _ h

theorem outer (l : Ready r) (a : Active A r z) (h : 4≤k)
    (p : 4+Horizon.roof B D*k≤m) :
    Below (pool A S r z k) (pool A S r z m) := by
  apply Scope.increase
  apply A.more (A.both (ongoing l a h) (ongoing l a (by omega:4≤m)))
  intro n w
  let g := (r n).all
  have dd := Horizon.close_self g.arena.graph g.thin g.arena.shines
    g.arena.gap (g.sub.subset w.1.1)
  have c := g.nest (z n) k (z n) m w.1 w.2 (Nat.le_trans (Nat.add_le_add_right dd _) p)
  exact book_more c.1 c.2

theorem common_pool (l : Ready r) (a : Active A r z)
    {w : List K} (h : ∀b∈w,visible A S r z b) :
    ∃k,4≤k ∧ Lifted (reduction A K) (pool A S r z k) w := by
  induction w with
  | nil => exact ⟨4,Nat.le_refl _,by unfold Lifted;simp⟩
  | cons b w ih =>
    obtain ⟨x,⟨k,c,sub⟩,hx⟩ := h b (by simp)
    obtain ⟨j,d,m⟩ := ih (fun u r=>h u (List.mem_cons_of_mem _ r))
    let l₁ := 4+Horizon.roof B D*k
    let l₂ := 4+Horizon.roof B D*j
    refine ⟨l₁+l₂,by unfold l₁;omega,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hw
    · exact ⟨x,outer l a c (Nat.le_add_right l₁ l₂) sub,hx⟩
    obtain ⟨v,cv,jv⟩ := m _ hw
    exact ⟨v,outer l a d (Nat.le_add_left l₂ l₁) cv,jv⟩


end
end Aperture101.Germ

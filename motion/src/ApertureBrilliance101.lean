import ApertureAngle101
/- No single public angular coordinate; global rank of every three-angle chart. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {V₀:Type}

open CapVal101 CapViewAD101 Variation Array101.Hol
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
variable {B D p:Nat} {R:Nat→Sheet V₀ K B D} {z₀:Nat→Quad V₀}

open Array101.OrderCut Array101.Band


def Triple (S:K→Prop) (θ:Role→K) :=
  ∀i j k:Role,i≠j→i≠k→j≠k→Free S [θ i,θ j,θ k]

theorem one_fence (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
    (l:Germ.Ready R) (i:Role) (x:K) :
    Fence A R (fun z=>Follows A (bearing R z i) x):=by
  intro Q _
  obtain ⟨m,_,ε,f,u⟩:=Motion.solo_rare law cg bar cp (B:K) (4*D) Q i
  let U:=fun n (e:Quad V₀)=>Box ε ((R n).x (name i e)-x)
  refine ⟨U,A.tails ⟨m,?_⟩,fun _ _ h=>h ε f⟩
  intro n r
  have a:=(R n).all
  have den:(R n).s.length^2≤4*D*(R n).W.length:=by rw [Nat.pow_two];exact a.dense
  have raw:Raw (R n).s (R n).t (R n).x (R n).y (R n).Z (B:K):=
    ⟨a.arena.graph,a.thin,a.arena.shines,a.arena.gap,a.arena.box⟩
  exact Nat.le_of_lt (u (Nat.le_trans r (Nat.le_trans (Nat.le_succ _) (l n))) den (raw.restrict a.sub) x)

def one_bad (A:Ultra) (R:Nat→Sheet V₀ K B D) (J:Nat→List K) (n:Nat) (z:Nat→Quad V₀) :=
  ∃i∈roster,∃x∈J n,Follows A (bearing R z i) x

theorem one_fences (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (l:Germ.Ready R) (J:Nat→List K) (n:Nat) : Fence A R (one_bad A R J n):=
  Fence.finite _ fun i _=>Fence.finite _ fun x _=>one_fence law cg bar cp l i x

theorem live_one (cp:Supremum K) {seed:Nat→List (Meter V₀ K)}
    (lst:Listed (permanent cp seed A) J) (p:Person A R z₀ θ t)
    (h:∀n,¬one_bad A R J n z₀):∀i:Role,¬Dep (permanent cp seed A) (θ i):=by
  intro i m
  obtain ⟨k,r⟩:=lst (permanent_closed m)
  exact h k ⟨i,all_names _,_,r,p.witnessed _⟩

variable {W:Palette.Task K} {deck:Nat→List K} {tag:Mobile K}
theorem triple_focus (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (s:Base S) (d:Listed S deck)
    (h:¬EmptyCore V₀ W) : ∃v:Role→K, Focus W (v .A) (v .B) (v .C) (v .D) ∧ Triple S v:=by
  obtain ⟨B,D,hb,hd,R,l,t⟩:=steady cp h
  have ev:free.p (fun n=>(R n).W.length ≤ 1*(part (R n).W (fun _=>True)).length):=by
    apply free.all
    intro n;simp [Net.part];rw [List.filter_eq_self.mpr (by simp)];exact Nat.le_refl _
  let aux:Nat→List (Meter V₀ K):=fun _=>[]
  let meters:=Meridian.full cp R deck aux
  obtain ⟨e,_⟩:=many free l
  let J:=fun n=>(library cp meters n).map (readOrZero free e)
  obtain ⟨z,a,v,_,o,esc,_,k⟩:=zenith law cg bar cp l hd hb s d (fun _=>0)
    (by decide:0<1) (P:=fun _ _=>True) ev (one_bad free R J) (one_fences law cg bar cp l J)
    aux (plants J)
  have f:=(k []).2.1
  have lp:=list_permanent cp meters free e
  have f₁:=live_one cp lp f.toPerson (esc [])
  have f₂:=sovereign cp law bar cg f.toStation lp (k []).2.2
  refine ⟨v [],Person_focus cp (o.live []) f.toPerson t,?_⟩
  intro i j k ij ik jk
  exact free_below (full_ground cp R d aux free) (f₂ i j k ij ik jk (f₁ i) (f₁ j) (f₁ k))

end
end Aperture101.Dial

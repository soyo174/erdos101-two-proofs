import ApertureArc101
import BandAxes101
/- Unconditional angular activity: two predicted axes cannot both be public. -/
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

def paired (A:Ultra) (R:Nat→Sheet V₀ K B D) (i j:Role) (x y:K) (z:Nat→Quad V₀) :=
  i≠j ∧ Follows A (bearing R z i) x ∧ Follows A (bearing R z j) y

theorem two_fence (law:NoCode V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
    (l:Germ.Ready R) (i j:Role) (x y:K) : Fence A R (paired A R i j x y):=by
  by_cases eq:i=j
  · exact (Fence.empty A R).mono (fun _ _ h=>h.1 eq)
  intro Q _
  obtain ⟨m,_,ε,f,u⟩:=avoid_two law bar cp eq (B:K) (4*D) Q
  let U:=fun n (e:Quad V₀)=>Box ε ((R n).x (name i e)-x) ∧ Box ε ((R n).x (name j e)-y)
  refine ⟨U,A.tails ⟨m,?_⟩,fun _ _ h=>A.both (h.2.1 ε f) (h.2.2 ε f)⟩
  intro n r
  have a:=(R n).all
  have den:(R n).s.length^2≤4*D*(R n).W.length:=by rw [Nat.pow_two];exact a.dense
  have raw:Raw (R n).s (R n).t (R n).x (R n).y (R n).Z (B:K):=
    ⟨a.arena.graph,a.thin,a.arena.shines,a.arena.gap,a.arena.box⟩
  exact u (Nat.le_trans r (Nat.le_trans (Nat.le_succ _) (l n))) den (raw.restrict a.sub) x y

def two_bad (A:Ultra) (R:Nat→Sheet V₀ K B D) (J:Nat→List K) (n:Nat) (z:Nat→Quad V₀) :=
  ∃i∈roster,∃j∈roster,∃k∈List.range (n+1), ∃m∈List.range (n+1),
    ∃x∈J k,∃y∈J m,paired A R i j x y z

theorem pair_fence (law:NoCode V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
    (l:Germ.Ready R) (J:Nat→List K) (n:Nat) : Fence A R (two_bad A R J n):=
  Fence.finite _ fun i _=>Fence.finite _ fun j _=>Fence.finite _ fun _ _=>
    Fence.finite _ fun _ _=>Fence.finite _ fun x _=>Fence.finite _ fun y _=>
      two_fence law bar cp l i j x y

def Alive (S:K→Prop) (θ:Role→K) :=
  ∀i j:Role,i≠j→Dep S (θ i)→Dep S (θ j)→False

theorem live_pair (cp:Supremum K) {seed:Nat→List (Meter V₀ K)}
    (byS:Below S (permanent cp seed A))
    (lst:Listed (permanent cp seed A) J) (p:Person A R z₀ θ t)
    (h:∀n,¬two_bad A R J n z₀) : Alive S θ:=by
  intro i j d f g
  obtain ⟨k,r⟩:=lst (permanent_closed (f.lift byS))
  obtain ⟨m,u⟩:=lst (permanent_closed (g.lift byS))
  exact h (k+m) ⟨i,all_names _,j,all_names _,k,List.mem_range.mpr (by omega),
    m,List.mem_range.mpr (by omega),_,r,_,u,d,p.witnessed _,p.witnessed _⟩

variable {W:Palette.Task K} {deck:Nat→List K} {tag:Mobile K}
theorem live_focus (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (s:Base S) (d:Listed S deck)
    (h:¬EmptyCore V₀ W) : ∃v:Role→K, Focus W (v .A) (v .B) (v .C) (v .D) ∧ Alive S v:=by
  obtain ⟨B,D,hb,hd,R,l,t⟩:=steady cp h
  have ev:free.p (fun n=>(R n).W.length ≤ 1*(part (R n).W (fun _=>True)).length):=by
    apply free.all
    intro n;simp [Net.part];rw [List.filter_eq_self.mpr (by simp)];exact Nat.le_refl _
  let aux:Nat→List (Meter V₀ K):=fun _=>[]
  let meters:=Meridian.full cp R deck aux
  obtain ⟨e,_⟩:=many free l
  let J:=fun n=>(library cp meters n).map (readOrZero free e)
  obtain ⟨z,a,v,_,o,esc,_,k⟩:=zenith law cg bar cp l hd hb s d (fun _=>0)
    (by decide:0<1) (P:=fun _ _=>True) ev (two_bad free R J) (pair_fence law bar cp l J)
    aux (fun _=>[])
  have f:=(k []).2.1
  exact ⟨v [],Person_focus cp (o.live []) f.toPerson t, live_pair cp
    (full_ground cp R d aux free) (list_permanent cp meters free e) f.toPerson (esc [])⟩

theorem alive_avoid (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (d:Listed S deck)
    (bad:∀u v:K,∀x:Role→K,Focus (localTask tag u v) (x .A) (x .B) (x .C) (x .D) →
      ¬Alive (Gen S [u,v]) x) : MobileAvoid V₀ tag:=by
  apply mobile_weak cg cp
  intro u v
  apply Classical.byContradiction
  intro no
  obtain ⟨T,L,b,w,g,j,r⟩:=host_deck cp u v deck
  have inc:Below (Gen S [u,v]) T:=by
    apply Gen.into b
    · intro a h
      obtain ⟨m,p⟩:=d h
      exact r m a p
    · intro i h;simp at h;rcases h with rfl|rfl <;> assumption
  obtain ⟨x,h,e⟩:=live_focus law cg bar cp b w no
  exact bad u v x h (fun _ _ d a b=>e _ _ d (a.lift inc) (b.lift inc))

end
end Aperture101.Dial

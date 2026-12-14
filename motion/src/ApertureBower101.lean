import ApertureOrchard101
/- One permanent field and all words: every triple of nonconstant limiting angles is free. -/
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
variable {P: Nat→Quad V₀→Prop}

theorem bower (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
    (l:Germ.Ready R) (hd:0<D) (hb:0<B) (b:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V₀) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V₀ K)) (U:Nat→List (Relation K)) (base:V₀) (Q:Nat→View R) :
    let F:=network cp base A R L seed
    let T:=permanent cp F A
    ∃(z:Nat→Quad V₀) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      Controls T (visible A S R z) (8192*Horizon.limitSize B D) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        Zenith cp F A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V₀ U (v w) ∧ Satellite cp F A R (path R z w) (v w) ∧
        Gleam T A Q (path R z w) (v w) ∧
        Alive T (v w) ∧ Shimmer T A Q (path R z w) (v w) ∧
        Sovereign T (v w) ∧ Constellation T (v w):=by
  let F:=network cp base A R L seed
  let T:=permanent cp F A
  let z₀:Nat→Quad V₀:=fun _=>⟨base,base,base,base⟩
  let J:=fun n=>(library cp F n).map (readOrZero A z₀)
  have lst:Listed T J:=list_permanent cp F A z₀
  obtain ⟨z,a,v,h,o,r,k,j⟩:=lucent law cg bar cp l hd hb b ls gnd hp few
    other d seed (fun n=>U n++plants J n) base Q
  refine ⟨z,a,v,h,o,r,k,?_⟩
  intro w
  obtain ⟨f,u,t,q,b,alive,sh⟩:=j w
  have seen:avoidsEvery V₀ (plants J) (v w):=
    fun n Z m=>t n Z (List.mem_append_right _ m)
  have fr:=sovereign cp law bar cg u.toStation lst seen
  exact ⟨f,u,fun n Z m=>t n Z (List.mem_append_left _ m),q,b,alive,sh,fr,fr.sky alive⟩

variable {W:Palette.Task K} {deck:Nat→List K} {tag:Mobile K}
theorem star_focus (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (s:Base S) (d:Listed S deck)
    (h:¬EmptyCore V₀ W) : ∃v:Role→K, Focus W (v .A) (v .B) (v .C) (v .D) ∧ Constellation S v:=by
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
    aux (plants J)
  have f:=(k []).2.1
  have lp:=list_permanent cp meters free e
  have f₁:=live_pair cp (Below.self _) lp f.toPerson (esc [])
  have f₂:=sovereign cp law bar cg f.toStation lp (k []).2.2
  exact ⟨v [],Person_focus cp (o.live []) f.toPerson t,(f₂.sky f₁).below (full_ground cp R d aux free)⟩

theorem sky_avoid (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (d:Listed S deck)
    (bad:∀u v:K,∀x:Role→K,Focus (localTask tag u v) (x .A) (x .B) (x .C) (x .D) →
      ¬Constellation (Gen S [u,v]) x) : MobileAvoid V₀ tag:=by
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
  obtain ⟨x,h,e⟩:=star_focus law cg bar cp b w no
  exact bad u v x h (e.below inc)

end
end Aperture101.Dial

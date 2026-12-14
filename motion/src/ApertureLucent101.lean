import ApertureCoronet101
/- Simultaneous relative angular rank in every bounded word and countable list of views. -/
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

theorem lucent (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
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
        Alive T (v w) ∧ Shimmer T A Q (path R z w) (v w):=by
  let F:=network cp base A R L seed
  let T:=permanent cp F A
  let z₀:Nat→Quad V₀:=fun _=>⟨base,base,base,base⟩
  let J:=fun n=>(library cp F n).map (readOrZero A z₀)
  have lst:Listed T J:=list_permanent cp F A z₀
  obtain ⟨z,a,v,h,o,r,k,j⟩:=arc law cg bar cp l hd hb b ls gnd hp few
    (fun j z=>other j z ∨ two_bad A R J j z ∨ any_obscured T J A Q j z)
    (fun j=>(d j).or ((pair_fence law bar cp l J j).or
      (coronet_fences l hd hb (coronets law cg bar cp lst) Q j))) seed U base Q
  refine ⟨z,a,v,h,o,fun w i g=>r w i (.inl g),k,?_⟩
  intro w
  obtain ⟨f,u,t,q,b⟩:=j w
  exact ⟨f,u,t,q,b,live_pair cp (fun _ a=>a) lst u.toPerson (fun n g=>r w n (.inr (.inl g))),
    lit_up cp lst u.toPerson (fun n g=>r w n (.inr (.inr g)))⟩


end
end Aperture101.Dial

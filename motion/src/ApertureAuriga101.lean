import ApertureLantern101
/- Rank five over a dual location, with no algebraic cross ratio hypothesis. -/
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

theorem auriga (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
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
        Sovereign T (v w) ∧ Constellation T (v w) ∧ Luster T A Q (path R z w) (v w):=by
  let F:=network cp base A R L seed
  let T:=permanent cp F A
  let z₀:Nat→Quad V₀:=fun _=>⟨base,base,base,base⟩
  let J:=fun n=>(library cp F n).map (readOrZero A z₀)
  have lst:Listed T J:=list_permanent cp F A z₀
  obtain ⟨z,a,v,h,o,r,k,j⟩:=bower law cg bar cp l hd hb b ls gnd hp few
    (fun j z=>other j z ∨ any_darkened T J A Q j z)
    (fun j=>(d j).or (eclipse_fences l hd hb (eclipses law cg bar cp lst) Q j)) seed U base Q
  refine ⟨z,a,v,h,o,fun w i g=>r w i (.inl g),k,?_⟩
  intro w
  obtain ⟨f,u,t,q,b,g,l,d,x⟩:=j w
  exact ⟨f,u,t,q,b,g,l,d,x,rising cp lst u.toPerson (fun n m=>r w n (.inr m))⟩

theorem rank_five {γ δ η:Nat→K} {cp:Supremum K} {seed:Nat→List (Meter V₀ K)}
    {base:V₀} {Q:Nat→View R}
    (w:screenLine A R z₀ γ δ η x y) (touched:touched A R z₀)
    (meter:lensHeight R γ δ η∈seed m) (view:Q k=focusLens R γ δ η)
    (p:Zenith cp (network cp base A R L seed) A S R z₀ θ t)
    (sat:Satellite cp (network cp base A R L seed) A R z₀ θ)
    (gl:Luster (permanent cp (network cp base A R L seed) A) A Q z₀ θ):
    let T:=permanent cp (network cp base A R L seed) A
    (T x ∧ T y) ∨
      ∃q:Role,∀i j l:Role,i≠j→i≠l→j≠l→i≠q→j≠q→l≠q→Free T [x,y,θ i,θ j,θ l]:=by
  intro T
  obtain ⟨q,t₀⟩:=gl k x y (by rw [view];exact read_screen w)
  rcases w.location touched meter p sat with g|g
  · exact .inl g
  exact .inr ⟨q,fun i j l u v w a b c=>freeOver g (Gen.base _ _) (Gen.sub _ _)
    (fun _ d=>Gen.has _ d) (t₀ i j l u v w a b c)⟩

end
end Aperture101.Dial

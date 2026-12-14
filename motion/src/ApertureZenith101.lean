import ApertureThird101
/- Join local regular curves and countable saturation to every word on one bounded-rank orbit. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

open Array101.Abel.Palette


open Sundial Array101.Abel

structure Zenith (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (S:K→Prop)
    (R:Nat→Sheet V K B D) (z:Nat→Quad V) (v:Role→K) (t:K) : Prop extends
    Station cp seed A S R z v t where
  split : Sundial.escape (permanent cp seed A) v

theorem Zenith.three (j:Zenith cp seed A S R z v t)
    (h:Dep (permanent cp seed A) (crossRatio v)) :
    Triples (permanent cp seed A) v :=
  j.split.three (permanent_base _ _ _) (fun _ _ e=>j.toStation.allPairs h e)
    j.toPerson.meets (permanent_closed h)

theorem Zenith.independent (j:Zenith cp seed A S R z v t)
    (nd:∀q,¬permanent cp seed A (v q))
    {T:K→Prop} (d:Base T) (f:FiniteOver (Gen (permanent cp seed A) [x,y]) T)
    (a:∀i,T (v i)) : False :=
  j.split.above (permanent_base _ _ _) d (fun i k e=>j.toStation.freePair e (nd i) (nd k)) f a

theorem zenith (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (u:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) (U:Nat→List (Relation K)) :
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      Controls (permanent cp (full cp R L seed) A) (visible A S R z)
        (8192*Horizon.limitSize B D) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        Zenith cp (full cp R L seed) A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V U (v w) := by

  let i:V:=(R 0).s[0]'(by have:=l 0;omega)
  let f:=full cp R L seed
  let z₀:Nat→Quad V:=fun _=>⟨i,i,i,i⟩
  let M:=fun n=>(library cp f n).map (readOrZero A z₀)
  have lm:Listed (permanent cp f A) M:=list_permanent cp f A z₀
  obtain ⟨z,a,v,hit,orb,off,ctrl,h⟩:=observatory cg bar cp l hd hb u ls gnd hp few other d seed
    (fun j=>U j++Sundial.catalog M j)
  refine ⟨z,a,v,hit,orb,off,ctrl,?_⟩
  intro w
  obtain ⟨seen,st,av⟩:=h w
  have e:avoidsEvery V (Sundial.catalog M) (v w):=fun j F m=>av j F (List.mem_append_right _ m)
  exact ⟨seen,⟨st,escape_of_avoid cp law bar cg (permanent_base _ _ _) lm e⟩,
    fun j F m=>av j F (List.mem_append_left _ m)⟩
end
end Aperture101.Meridian

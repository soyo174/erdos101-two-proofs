import ApertureAntenna101
/- For every pair of distinct roles, their reading fields intersect exactly in the same countable field. -/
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

structure Station (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (S:K→Prop)
    (R:Nat→Sheet V K B D) (z:Nat→Quad V) (v:Role→K) (t:K) : Prop extends
    StarChart cp seed A S R z v t where
  joint : ∀q l:Role,q≠l→∀x:K,
    knows cp seed A z q x→knows cp seed A z l x→permanent cp seed A x

theorem Station.dependency (h:Station cp seed A S R z v t) (d:q≠l')
    (a:knows cp seed A z q x) (b:Dep (knows cp seed A z l') x) :
    permanent cp seed A x := h.joint _ _ d _ a (known_algebraic b)

theorem Station.cross_A (h:Station cp seed A S R z v t) (d:q≠l')
    (a:knows cp seed A z q x) (b:knows cp seed A z l' y)
    (u:¬permanent cp seed A x) (w:¬permanent cp seed A y) :
    Free (permanent cp seed A) [x,y] := by
  refine .cons (fun e=>u (permanent_closed e)) (.cons ?_ .nil)
  have r:Below (Gen (permanent cp seed A) [x]) (knows cp seed A z q) :=
    Gen.into (known_base _ _ _ _ _) (permanent_under _ _ _ _ _) (by
      intro i m
      rw [List.mem_singleton.mp m]
      exact a)
  exact fun i=>w (h.joint _ _ d _ (known_below r _ i) b)

theorem Station.freePair (h:Station cp seed A S R z v t) (d:q≠l')
    (u:¬permanent cp seed A (v q)) (w:¬permanent cp seed A (v l')) :
    Free (permanent cp seed A) [v q,v l'] :=
  h.cross_A d (h.own _) (h.own _) u w

theorem Station.noConstantRow (h:Station cp seed A S R z v t) (k:Nat)
    (d:v (spinRole k .A)≠v (spinRole k .B)) :
    ∃i:Role,i≠spinRole k .D ∧ ¬permanent cp seed A (v i) := by
  apply Classical.byContradiction
  intro no
  have r (i:Role) (m:i≠.D) : permanent cp seed A (v (spinRole k i)) :=
    Classical.byContradiction (fun g=>no ⟨_,spin_ne k m,g⟩)
  have a:=r .A (by intro e;cases e)
  have b:=r .B (by intro e;cases e)
  have c:=r .C (by intro e;cases e)
  have z0 := permanent_base cp seed A
  have j:=h.avoid k _ _ _ (z0.sub b c z _) (z0.sub c a z _) (z0.sub b a z _)
    (by grind) (by grind)
  grind

theorem Station.blind (h:Station cp seed A S R z v t) (q:Role) :
    ∃i:Role,i≠q ∧ ¬permanent cp seed A (v i) := by
  have r:=h.toPerson.meets
  cases q with
  | A=>exact h.noConstantRow 1 r.bc
  | B=>exact h.noConstantRow 2 r.cd
  | C=>exact h.noConstantRow 3 r.ad.symm
  | D=>exact h.noConstantRow 0 r.ab

theorem Station.two (h:Station cp seed A S R z v t) :
    ∃q l:Role,q≠l ∧ Free (permanent cp seed A) [v q,v l] := by
  obtain ⟨i,_,a⟩:=h.blind .A
  obtain ⟨j,d,b⟩:=h.blind i
  exact ⟨j,i,d,h.freePair d b a⟩

theorem Station.allPairs (h:Station cp seed A S R z v t)
    (j:Dep (permanent cp seed A) (crossRatio v)) (d:q≠l') :
    Free (permanent cp seed A) [v q,v l'] := by
  have b (i:Role) (w:permanent cp seed A (v i)) :=
    h.toCompass.secret (permanent_closed j z) i (w z)
  exact h.freePair d (b _) (b _)

theorem station_control {U:K→Prop} {N:Nat} (c:Controls S U N)
    (d:Below S (permanent cp seed A)) : Controls (permanent cp seed A) U N := by
  obtain ⟨b,i,e,f⟩:=c
  exact ⟨b,i,e,fun x t=>(f x t).lift (Gen.down d (List.Subset.refl _))⟩

theorem observatory (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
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
        Station cp (full cp R L seed) A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V U (v w) := by
  let H:=library cp (full cp R L seed)
  obtain ⟨z,a,v,h,o,c,r⟩:=satellites cg bar cp l hd hb u ls gnd hp few
    (fun j z=>other j z ∨ hush R A (H j) z)
    (fun j=>(d j).or (hush_fence hd _)) (feedback cp R L seed) U
  refine ⟨z,a,v,h,o,fun w j h=>c w j (.inl h),
     station_control o.rank (full_ground cp R ls _ _),?_⟩
  intro w
  refine ⟨(r w).1,⟨(r w).2.1,?_⟩,(r w).2.2⟩
  exact fun _ _ m _=>joint_permanent (spanned cp R L seed) (fun j h=>c w j (.inr h)) m
end
end Aperture101.Meridian

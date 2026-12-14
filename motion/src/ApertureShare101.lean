import ApertureRelays101
/- Every two nearby label readers with distinct limiting angles are linearly disjoint over the shared field. -/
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


def Unlinked (S F G:K→Prop) :=
  ∀l:List K,(∀y∈l,G y)→∀x,G x→Span F l x→Span S l x

variable {base:V}

theorem poles (link:Linked cp base A R seed) (ok:∀j,¬blackout cp base A R seed j z)
    (f:touched A R z') (h:Germ.Close A R z z')
    (u:Follows A (bearing R z q) x) (v:Follows A (bearing R z' l') y) (d:x≠y) :
    Unlinked (permanent cp seed A) (knows cp seed A z q) (knows cp seed A z' l') := by
  intro L a w b p
  obtain ⟨j,g,g₀,o⟩:=b
  obtain ⟨r,c,k,auth,t⟩:=realizable p a 1 (known_base cp seed A z q).one
  rw [Semiring.one_mul] at t
  obtain ⟨m,d₀⟩:=bounded_terms cp auth
  have e:=library_grows cp seed
  have c₁:=e j (r+j) (by omega) g₀
  have c₂:c⊆listedPairs (library cp seed (r+j)):=fun _ i=>pairs_grow (e r _ (by omega)) (k i)
  have test:=linear_hit (α₁:=labels z q) (β₁:=labels z' l') d₀ t
    (show Follows A (fun n=>g n (labels z' l' n)) w from o)
  obtain ⟨i,α,t,e⟩:=sights (defended ok c₂ c₁) cp f h u v d test
  exact constant_relation e (link (r+j) c c₂ g c₁ m i _ t) auth o

def Satellite (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra)
    (R:Nat→Sheet V K B D) (z:Nat→Quad V) (v:Role→K) :=
  ∀q:Role,∀z':Nat→Quad V,touched A R z'→Germ.Close A R z z'→
  ∀r:Role,∀y:K,Follows A (bearing R z' r) y→v q≠y→
    Unlinked (permanent cp seed A) (knows cp seed A z q) (knows cp seed A z' r)

theorem nearby {z'':Nat→Quad V} (h:Germ.Close A R z z') (g:Germ.Close A R z z'') :
    Germ.Close A R z' z'' := by
  obtain ⟨u,a⟩:=h.rev
  obtain ⟨v,b⟩:=g
  refine ⟨u+v,A.more (A.both a b) ?_⟩
  intro n r
  exact Nat.le_trans (Radar.triangle _ _ _ _ _ _ _) (Nat.add_le_add r.1 r.2)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem active_touched (h:Germ.Active A R z) : touched A R z :=
  A.more h fun n v=>(R n).all.sub.subset v

open Array101.Abel

theorem galaxy (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (u:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) (U:Nat→List (Relation K)) (base:V) :
    let F:=network cp base A R L seed
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      Controls (permanent cp F A) (visible A S R z)
        (8192*Horizon.limitSize B D) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        Zenith cp F A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V U (v w) ∧ Satellite cp F A R (path R z w) (v w) := by
  let F:=network cp base A R L seed
  obtain ⟨z,a,v,h,o,r,b,c⟩:=zenith law cg bar cp l hd hb u ls gnd hp few
    (fun j w=>other j w ∨ blackout cp base A R F j w)
    (fun j=>(d j).or (blackout_fence cp base A R F j hd))
    (neutral cp base A R L seed) U
  refine ⟨z,a,v,h,o,fun w j h=>r w j (.inl h),b,?_⟩
  intro w
  obtain ⟨v₀,v₁,v₂⟩:=c w
  refine ⟨v₀,v₁,v₂,?_⟩
  intro q z' t h r' y s j
  exact poles (has_links cp base A R L seed) (fun i c=>r w i (.inr c))
    t h (v₁.toPerson.witnessed q) s j

end
end Aperture101.Meridian

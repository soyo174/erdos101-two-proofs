import ApertureQuantiles101
/- Two readings on distinct slots with equal limits force some globally fixed empirical quantile. -/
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

def beacon (R:Nat→Sheet V K B D) (g:Meter V K) (k i n:Nat) :=
  (census (R n).s (g n) k).getD i 0

def silent (R:Nat→Sheet V K B D) (A:Ultra) (q l:Role)
    (f g:Meter V K) (z:Nat→Quad V) :=
  q≠l ∧ ∃u:K,Follows A (testedAt f z q) u ∧ Follows A (testedAt g z l) u ∧
    ∀k i:Nat,i<k→¬Follows A (beacon R g k i) u

theorem between_limit (m:Follows A X x) (n:Follows A Y x) {Z:Nat→K}
    (v:A.p (fun n=>bracket (X n) (Y n) (Z n))) : Follows A Z x := by
  intro ε e
  exact A.more (A.both v (A.both (m _ e) (n _ e))) (by
    intro i h; unfold bracket Box at *;grind)

theorem hears (r:silent R A q l' f g z) (p:0<k) :
    A.p (fun n=>runAt (R n).s k q l' (f n) (g n) (z n)) := by
  obtain ⟨_,x,a,b,c⟩:=r
  rcases A.side (fun n=>runAt (R n).s k q l' (f n) (g n) (z n)) with yes|no
  · exact yes
  have hit : A.p (fun n=>∃i∈List.range k, bracket (testedAt f z q n)
       (testedAt g z l' n) (beacon R g k i n)) := by
    apply A.more no
    intro n h
    apply Classical.byContradiction
    intro miss
    apply h
    intro u i e
    obtain ⟨j,d,l⟩:=List.getElem_of_mem i
    have jk := Nat.lt_of_lt_of_le d (census_spec (R n).all.arena.graph.nv p (g n)).1
    have r : beacon R g k j n=u := by
      unfold beacon
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem d,l]
      rfl
    exact miss ⟨j,List.mem_range.mpr jk,by rw [r];exact e⟩
  obtain ⟨j,o,r⟩:=A.some (List.range k)
    (fun n i=>bracket (testedAt f z q n) (testedAt g z l' n) (beacon R g k i n)) hit
  exact False.elim (c k j (List.mem_range.mp o) (between_limit a b r))

theorem silent_fence (hd:0<D) (q l:Role) (f g:Meter V K) :
    Fence A R (silent R A q l f g) := by
  by_cases bad:q=l
  · exact (Fence.empty _ _).mono fun _ _ r=>r.1 bad
  intro Q p
  have h:=Nat.mul_pos (by decide:0<4) hd
  refine ⟨fun n=>runAt (R n).s (4*D*Q) q l (f n) (g n), A.all ?_,
    fun _ _ v=>hears v (Nat.mul_pos h p)⟩
  intro n
  have o:=(R n).all
  have gr:=o.arena.graph
  have sub:=gr.restrict (List.Sublist.refl _) o.sub
    (fun _ i=>gr.g.vertices _ (o.sub.subset i))
  have u:=run_bound sub bad (Nat.mul_pos h p) (f n) (g n)
  rw [Nat.mul_assoc (4*D) Q] at u
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans u o.dense) h

def hush (R:Nat→Sheet V K B D) (A:Ultra) (U:List (Meter V K)) (z:Nat→Quad V) :=
  ∃q∈compassList,∃l∈compassList,∃f∈U,∃g∈U,silent R A q l f g z

theorem hush_fence (hd:0<D) (U:List (Meter V K)) : Fence A R (hush R A U) := by
  unfold hush
  refine Fence.finite _ fun q _=>Fence.finite _ fun l _=>
    Fence.finite _ fun f _=>Fence.finite _ fun g _=>silent_fence hd q l f g

def permanent (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (x:K) :=
  ∀(z:Nat→Quad V) (q:Role),knows cp seed A z q x

theorem permanent_base (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) :
    Base (permanent cp seed A) := by
  have b:=known_base cp seed A
  exact ⟨fun z q=>(b z q).zero,fun z q=>(b z q).one,
    fun x y z q=>(b z q).sub (x z q) (y z q),fun x y z q=>(b z q).mul (x z q) (y z q),
    fun x e z q=>(b z q).inv (x z q) e⟩

theorem permanent_under (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra)
    (z:Nat→Quad V) (q:Role) : Below (permanent cp seed A) (knows cp seed A z q) :=
  fun _ h=>h z q

theorem permanent_closed (h:Dep (permanent cp seed A) x) : permanent cp seed A x :=
  fun z q=>known_below (permanent_under cp seed A z q) _ h

def casts (R:Nat→Sheet V K B D) (g:Meter V K) (k i:Nat) : Meter V K :=
  fun n _=>beacon R g k i n

def CompleteDeck (cp:Supremum K) (R:Nat→Sheet V K B D)
    (seed:Nat→List (Meter V K)) :=
  ∀m,∀g∈library cp seed m,∀k i:Nat,i<k→∃n,casts R g k i∈seed n

theorem joint_permanent (s:CompleteDeck cp R seed)
    (clear:∀j,¬hush R A (library cp seed j) z)
    (d:q≠l') (u:knows cp seed A z q x) (v:knows cp seed A z l' x) :
    permanent cp seed A x := by
  obtain ⟨i,f,p,w⟩:=u
  obtain ⟨j,g,r,t⟩:=v
  apply Classical.byContradiction
  intro no
  have a:=library_grows cp seed
  apply clear (i+j)
  refine ⟨q,in_compassList _,l',in_compassList _,f,a i _ (by omega) p,g,a j _ (by omega) r,
    d,x,w,t,?_⟩
  intro k n l y
  obtain ⟨m,b⟩:=s j g r k n l
  exact no (fun z q=>known_seed (m:=m) (z:=z) (q:=q) b y)
end
end Aperture101.Meridian

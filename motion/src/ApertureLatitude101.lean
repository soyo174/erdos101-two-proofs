import ApertureWheel101
/- A word-independent fence for all cyclic calibrations. -/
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

def go : Role→Role
| .A => .B
| .B => .C
| .C => .D
| .D => .A

def spinRole : Nat→Role→Role
| 0,q => q
| k+1,q => go (spinRole k q)

theorem spin_label (e:Quad V) (q:Role) (k:Nat) :
    name (spinRole k q) e=name q (roll k e) := by
  induction k generalizing e with
  | zero=>rfl
  | succ k ih =>
    rw [spinRole,roll,←ih]
    cases spinRole k q <;> rfl

def request (A:Ultra) (R:Nat→Sheet V K B D) (k:Nat) (f g h:Meter V K) (z:Nat→Quad V) :=
  ∀δ:K,0<δ→A.p (fun n=>held (R n).x (f n) (g n) (h n) δ (roll k (z n)))

def scan (A:Ultra) (R:Nat→Sheet V K B D) (U:Nat→List (Meter V K))
    (m:Nat) (z:Nat→Quad V) :=
  ∃k∈List.range (m+1),∃f∈U m,∃g∈U m,∃h∈U m,request A R k f g h z

theorem request_fence (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (k:Nat) (f g h:Meter V K) :
    Fence A R (request A R k f g h) := by
  intro Q q
  obtain ⟨m,_,t⟩:=spinning cg bar cp (Nat.mul_pos (by decide : 0<4) hd) q k
  have b : (1:K)≤(B:K) := by
    cases B
    · omega
    rw [Semiring.natCast_succ];grind
  obtain ⟨δ,p,v⟩:=t _ b
  refine ⟨fun n e=>held (R n).x (f n) (g n) (h n) δ (roll k e),
    A.tails ⟨m,?_⟩,fun z _ u=>u δ p⟩
  intro n nm
  have a := (R n).all
  have gr := a.arena.graph
  have sub := gr.restrict (List.Sublist.refl _) a.sub
    (fun _ i=>gr.g.vertices _ (a.sub.subset i))
  have sh : Shines (R n).W (R n).x (R n).y (R n).Z :=
    fun _ i=>a.arena.shines _ (a.sub.subset i)
  have gp : Gap dots (R n).W (R n).x :=
    fun _ i _ v=>a.arena.gap _ (a.sub.subset i) _ (a.sub.subset v)
  exact v (Nat.le_trans nm (Nat.le_trans (Nat.le_succ _) (l n)))
    a.dense sub a.thin sh gp a.arena.box (f n) (g n) (h n)

theorem scan_fence (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (U:Nat→List (Meter V K)) (j:Nat) :
    Fence A R (scan A R U j) :=
  Fence.finite (U:=fun k z=>∃f∈U j,∃g∈U j,∃h∈U j,request A R k f g h z)
   (List.range (j+1)) fun k _=>
    Fence.finite (U:=fun f z=>∃g∈U j,∃h∈U j,request A R k f g h z) (U j) fun f _=>
      Fence.finite (U:=fun g z=>∃h∈U j,request A R k f g h z) (U j) fun g _=>
        Fence.finite (U:=fun h=>request A R k f g h) (U j) fun h _=>
          request_fence cg bar cp l hd hb k f g h

theorem follows_add (u:Follows A X x) (v:Follows A Y y) :
    Follows A (fun n=>X n+Y n) (x+y) := by
  have f:=u.sub ((Follows.fixed A 0).sub v)
  rw [show (fun n=>X n-(0-Y n))=(fun n=>X n+Y n) by funext n;grind,
      show x-(0-y)=x+y by grind] at f
  exact f

theorem high_enough (h:Follows A X x) (p:x≠0) :
    ∃t:K,0<t ∧ A.p (fun n=>X n≠0 ∧ t≤Net.rad (X n)) := by
  by_cases px:0<x
  · obtain ⟨t,u,m⟩:=scale_down (w:=2) (by grind) px
    refine ⟨t,u,A.more (h t u) ?_⟩
    intro n a
    have y : t≤X n := by unfold Box at a;grind
    exact ⟨by grind,by unfold Net.rad;grind⟩
  have nx:0< -x := by grind
  obtain ⟨t,u,m⟩:=scale_down (w:=2) (by grind) nx
  refine ⟨t,u,A.more (h t u) ?_⟩
  intro n a
  have y : X n≤ -t := by unfold Box at a;grind
  exact ⟨by grind,by unfold Net.rad;grind⟩

variable {b t c₁ c₂ c₃:K} {v:Role→K}

theorem request_true (person:Person A R z v t)
    (r₁:Follows A (testedAt f z (spinRole k .A)) c₁)
    (r₂:Follows A (testedAt g z (spinRole k .B)) c₂)
    (r₃:Follows A (testedAt h z (spinRole k .C)) c₃)
    (n:c₃≠0) (m:c₁+c₂=c₃)
    (l:v (spinRole k .A)*c₁+v (spinRole k .B)*c₂=v (spinRole k .C)*c₃) :
    request A R k f g h z := by
  obtain ⟨s,p,y⟩:=high_enough r₃ n
  intro δ j
  have i:= OrderedRing.mul_pos j p
  have a:=(follows_add r₁ r₂).sub r₃
  have b:=(follows_add ((person.witnessed (spinRole k .A)).prod r₁)
      ((person.witnessed (spinRole k .B)).prod r₂)).sub ((person.witnessed (spinRole k .C)).prod r₃)
  rw [m,show c₃-c₃=0 by grind] at a
  rw [l,show v (spinRole k .C)*c₃-v (spinRole k .C)*c₃=0 by grind] at b
  apply A.more (A.both y (A.both (a _ i) (b _ i)))
  rintro d ⟨⟨w,q⟩,u,o⟩
  have bv:= OrderedRing.mul_le_mul_of_nonneg_left q (Std.le_of_lt j)
  have z0 (u:K):u-0=u := by grind
  simp only [testedAt,spin_label,z0] at bv w u o
  exact ⟨w,u.widen bv,o.widen bv⟩

def Shadowless (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (z:Nat→Quad V)
    (v:Role→K) :=
  ∀k:Nat,∀c₁ c₂ c₃:K,
    knows cp seed A z (spinRole k .A) c₁ →
    knows cp seed A z (spinRole k .B) c₂ →
    knows cp seed A z (spinRole k .C) c₃ →
    c₁+c₂=c₃ → v (spinRole k .A)*c₁+v (spinRole k .B)*c₂=v (spinRole k .C)*c₃ →
    c₃=0

theorem no_shadow (person:Person A R z v t)
    (cut:∀j,¬scan A R (library cp seed) j z) : Shadowless cp seed A z v := by
  rintro k a b c ⟨i,f,r,u⟩ ⟨j,g,s,v⟩ ⟨l,h,t,w⟩ e m
  apply Classical.byContradiction
  intro n
  have g0:=library_grows cp seed
  exact cut (i+j+l+k) ⟨k,List.mem_range.mpr (by omega),f,g0 _ _ (by omega) r,
    g,g0 _ _ (by omega) s,h,g0 _ _ (by omega) t,request_true person u v w n e m⟩

structure Compass (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (S:K→Prop)
    (R:Nat→Sheet V K B D) (z:Nat→Quad V) (v:Role→K) (t:K) : Prop extends
    Person A R z v t where
  foundation : ∀q,Below S (knows cp seed A z q)
  own : ∀q,knows cp seed A z q (v q)
  avoid : Shadowless cp seed A z v

variable {L:Nat→List K}

theorem north_star (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (u:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) :
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        Compass cp (extend R L seed) A S R (path R z w) (v w) (a w) := by
  obtain ⟨z,a,y,o,x⟩ := sanctuary cg bar cp l hd hb u gnd hp few
    (fun j u=>other j u ∨ scan A R (library cp (extend R L seed)) j u)
    (fun j=>(d j).or (scan_fence cg bar cp l hd hb (library cp (extend R L seed)) j))
  obtain ⟨v,b⟩ := Classical.axiomOfChoice fun w=>
    realize cp l o.active (o.live w) (o.close w) S (o.track w)
  refine ⟨z,a,v,y,o,fun w j h=>x w j (.inl h),?_⟩
  intro w
  refine ⟨(b w).2,(b w).1,known_ground cp ls _ _ _ _,
    ?_,no_shadow (b w).1 (fun j h=>x w j (.inr h))⟩
  intro q
  exact known_seed (m:=0) (f:=fun n=>(R n).x)
    (List.mem_append_left _ (List.mem_cons_self ..)) ((b w).1.witnessed _)
end
end Aperture101.Meridian

import ApertureSidereal101
/- A chart-independent sequence of cross ratios, one conditional predictor, and all rotations. -/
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

def guess (A:Ultra) (R:Nat→Sheet V K B D) (k:Nat) (l:Role) (X:Nat→K)
    (f:Meter V K) (z:Nat→Quad V) :=
  ∀δ:K,0<δ→A.p (fun n=>linked (X n) δ (R n).x l k (f n) (z n))

theorem guess_fence (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (k:Nat) (l':Role) (w:l'≠spinRole k .D) (X:Nat→K) (f:Meter V K) :
    Fence A R (guess A R k l' X f) := by
  intro Q q
  obtain ⟨m,_,t⟩:=telescope cg bar cp (Nat.mul_pos (by decide : 0<4) hd) q k
  have b : (1:K)≤(B:K) := by
    cases B
    · omega
    rw [Semiring.natCast_succ];grind
  obtain ⟨δ,p,v⟩:=t _ b
  refine ⟨fun n e=>linked (X n) δ (R n).x l' k (f n) e,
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
    a.dense sub a.thin sh gp a.arena.box l' w (X n) (f n)

theorem guess_true (r:Person A R z v t)
    (h:CrossValue (v (spinRole k .A)) (v (spinRole k .B)) (v (spinRole k .C))
      (v (spinRole k .D)) κ)
    (sx:Follows A X κ) (sy:Follows A (testedAt f z l') (v (spinRole k .D))) :
    guess A R k l' X f z := by
  let u (q:Role):=r.witnessed (spinRole k q)
  have a:=(sx.prod (((u .B).sub (u .A)).prod ((u .D).sub (u .C)))).sub
    (((u .C).sub (u .A)).prod ((u .D).sub (u .B)))
  have b:=sy.sub (u .D)
  have g:=sx.prod b
  have z0 (x:K) : x-x=0:=by grind
  rw [h.rel,z0] at a
  rw [z0] at b
  rw [z0,Semiring.mul_zero] at g
  intro δ d
  refine A.more (A.both (a _ d) (A.both (b _ d) (g _ d))) ?_
  rintro n ⟨x,y,p⟩
  have z1 (x:K):x-0=x:=by grind
  simp only [testedAt,spin_label,z1] at x y p
  exact ⟨x,y,p⟩

def compassList : List Role := [.A,.B,.C,.D]
theorem in_compassList (q:Role) : q∈compassList := by cases q <;> simp [compassList]

def lens (A:Ultra) (R:Nat→Sheet V K B D) (U:Nat→List (Meter V K)) (z':Nat→Quad V)
    (m:Nat) (z:Nat→Quad V) :=
  ∃k∈List.range (m+1),∃l∈compassList,∃f∈U m,∃g∈U m,
    l≠spinRole k .D ∧ guess A R k l (testedAt g z' .A) f z

theorem lens_fence (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (U:Nat→List (Meter V K)) (z':Nat→Quad V) (j:Nat) :
    Fence A R (lens A R U z' j) := by
  unfold lens
  refine Fence.finite _ fun k _=>Fence.finite _ fun i _=>
    Fence.finite _ fun f _=>Fence.finite _ fun g _=>?_
  by_cases e:i=spinRole k .D
  · exact (Fence.empty _ _).mono (fun _ _ h=>h.1 e)
  exact (guess_fence cg bar cp l hd hb k i e (testedAt g z' .A) f).mono (fun _ _ h=>h.2)

theorem never_predict (r:Person A R z v t)
    (gone:∀j,¬lens A R (library cp seed) z' j z)
    (h:CrossValue (v (spinRole k .A)) (v (spinRole k .B)) (v (spinRole k .C))
      (v (spinRole k .D)) κ)
    (u:knows cp seed A z' .A κ) (e:l'≠spinRole k .D) :
    ¬knows cp seed A z l' (v (spinRole k .D)) := by
  rintro ⟨i,f,p,q⟩
  obtain ⟨j,g,s,w⟩:=u
  have m:=library_grows cp seed
  exact gone (i+j+k) ⟨k,List.mem_range.mpr (by omega),l',in_compassList _,f,m _ _ (by omega) p,
    g,m _ _ (by omega) s,e,guess_true r h w q⟩

theorem escape_role (r:Person A R z v t)
    (gone:∀j,¬lens A R (library cp seed) z' j z)
    (u:knows cp seed A z' .A (crossRatio v)) (e:l'≠q) :
    ¬knows cp seed A z l' (v q) := by
  have b:=known_base cp seed A z' .A
  have h:=r.meets
  have z0:=b.mul u (b.inv (b.sub u b.one) h.away)
  have z1:=b.mul z0 (b.inv (b.sub z0 b.one) h.rotate.away)
  have z2:=b.mul z1 (b.inv (b.sub z1 b.one) h.rotate.rotate.away)
  cases q with
  | A=>exact never_predict (k:=1) r gone h.rotate z0 e
  | B=>exact never_predict (k:=2) r gone h.rotate.rotate z1 e
  | C=>exact never_predict (k:=3) r gone h.rotate.rotate.rotate z2 e
  | D=>exact never_predict (k:=0) r gone h u e

structure StarChart (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (S:K→Prop)
    (R:Nat→Sheet V K B D) (z:Nat→Quad V) (v:Role→K) (t:K) : Prop extends
    Compass cp seed A S R z v t where
  secretPair : Dep S (crossRatio v) → ∀l q:Role, l≠q → ¬knows cp seed A z l (v q)

theorem StarChart.pair (m:StarChart cp seed A S R z v t)
    (u:Dep S (crossRatio v)) (e:l'≠q) : ¬Dep (Gen S [v l']) (v q) := by
  have b : Below (Gen S [v l']) (knows cp seed A z l') :=
    Gen.into (known_base cp seed A z _) (m.foundation l') (by
      intro y s
      rw [List.mem_singleton.mp s]
      exact m.own l')
  exact fun h=>m.secretPair u _ _ e (known_below b _ h)

theorem starfield (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (u:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) :
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        StarChart cp (extend R L seed) A S R (path R z w) (v w) (a w) := by
  obtain ⟨i,_⟩:=List.exists_mem_of_ne_nil (R 0).s
    (by intro h;have w:=l 0;rw [h,List.length_nil] at w;omega)
  let z' : Nat→Quad V := fun _=>⟨i,i,i,i⟩
  let U:=library cp (extend R L seed)
  obtain ⟨z,a,v,g,o,avoid,h⟩:=north_star cg bar cp l hd hb u ls gnd hp few
    (fun j r=>other j r ∨ lens A R U z' j r)
    (fun j=>(d j).or (lens_fence cg bar cp l hd hb U z' j)) seed
  refine ⟨z,a,v,g,o,fun w j h=>avoid w j (.inl h),?_⟩
  intro w
  refine ⟨(h w).1,(h w).2,?_⟩
  intro a l₁ q e
  exact escape_role (h w).2.toPerson (fun j t=>avoid w j (.inr t))
    (known_below (known_ground cp ls R seed A z' .A) _ a) e
end
end Aperture101.Meridian

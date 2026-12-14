import ApertureLexicon101
/- Every preassigned countable family of label oracles may be closed under arbitrary algebraic extensions. -/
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

def extend (R:Nat→Sheet V K B D) (L:Nat→List K) (seed:Nat→List (Meter V K))
    (m:Nat) : List (Meter V K) :=
  (fun n=> (R n).x)::(L m).map (fun c _ _=>c)++seed m

def Listed (S:K→Prop) (L:Nat→List K) := ∀⦃z⦄,S z→∃m,z∈L m

variable {L:Nat→List K}

theorem known_ground (cp:Supremum K) (g:Listed S L)
    (R:Nat→Sheet V K B D) (seed:Nat→List (Meter V K))
    (A:Ultra) (z:Nat→Quad V) (q:Role) :
    Below S (knows cp (extend R L seed) A z q) := by
  intro x h
  obtain ⟨m,u⟩ := g h
  apply known_seed (m:=m) (f:=fun _ _=>x) _ (Follows.fixed A x)
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem u))

theorem known_x (cp:Supremum K) (g:Listed S L)
    (w:Follows A (fun n=>(R n).x (name q (z n))) x) :
    Below (Gen S [x]) (knows cp (extend R L seed) A z q) := by
  apply Gen.into (known_base _ _ _ _ _) (known_ground cp g _ _ _ _ _)
  intro i p
  obtain rfl:=List.mem_singleton.mp p
  exact known_seed (m:=0) (f:=fun n=>(R n).x)
    (List.mem_append_left _ (List.mem_cons_self ..)) w

theorem known_input (cp:Supremum K) (v:f∈seed m) (b:Follows A (testedAt f z q) x) :
    knows cp (extend R L seed) A z q x :=
  known_seed (m:=m) (List.mem_append_right _ v) b

def Sealed (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (z:Nat→Quad V)
    (t:K) := clearAt A (library cp seed) z t

theorem Sealed.reject {t w:K} (c:Sealed cp seed A z t) (pw:0<w)
    (la:knows cp seed A z .A (w*(t-1))) (lb:knows cp seed A z .B (w*t))
    (lc:knows cp seed A z .C w) : False := c w pw lc la lb

theorem Sealed.one {t:K} (c:Sealed cp seed A z t) (hi:1<t) :
    (knows cp seed A z .A t → ¬knows cp seed A z .B t) ∧
    (knows cp seed A z .A t → ¬knows cp seed A z .C t) ∧
    (knows cp seed A z .B t → ¬knows cp seed A z .C t) := by
  have u := known_base cp seed A z .A
  have v := known_base cp seed A z .B
  have w := known_base cp seed A z .C
  constructor
  · intro x y
    exact c.reject (w:=1) OrderedRing.zero_lt_one
      (by rw [Semiring.one_mul];exact u.sub x u.one)
      (by rw [Semiring.one_mul];exact y) w.one
  have np : 0<t := by grind
  have ne : t≠0 := by grind
  have nt : t-1≠0 := by grind
  constructor
  · intro x y
    exact c.reject (invpositive np) (u.mul (u.inv x ne) (u.sub x u.one))
      (by rw [Field.inv_mul_cancel ne];exact v.one) (w.inv y ne)
  intro x y
  exact c.reject (w:=(t-1)⁻¹) (invpositive (by grind))
    (by rw [Field.inv_mul_cancel nt];exact u.one)
    (v.mul (v.inv (v.sub x v.one) nt) x) (w.inv (w.sub y w.one) nt)


def splitRatio (v:Role→K) := (v .C-v .A)/(v .B-v .A)

structure Person (A:Ultra) (R:Nat→Sheet V K B D) (z:Nat→Quad V)
    (v:Role→K) (t:K) : Prop where
  witnessed : ∀q,Follows A (fun n=>(R n).x (name q (z n))) (v q)
  left : v .A+1 ≤ v .B
  middle : v .B+1 ≤ v .C
  right : v .C+1 ≤ v .D
  ratio : splitRatio v=t
  high : 1<t

theorem unit_near {X Y:Nat→K} (a:Follows A X x) (b:Follows A Y y)
    (h:A.p (fun n=>X n+1≤Y n)) : x+1≤y := by
  have d := compare_limit (Follows.fixed A 1) (b.sub a) (A.more h (by
    intro n i;grind))
  grind

theorem realize (cp:Supremum K) (l:Ready R) (x:Active A R z)
    {F:Nat→Quad V} (m:Active A R F) (u:Close A R z F) (S:K→Prop)
    (h:Follows A (fun n=>tau (R n) (F n)) c) :
    ∃v:Role→K,Person A R F v c ∧ ∀q,visible A S R z (v q) := by
  obtain ⟨v,a⟩ := Classical.axiomOfChoice fun q=>angles (S:=S) cp l x m u
    (i:=fun n=>name q (F n)) (A.all fun _=>chosen q _)
  have s : A.p (fun n=>(R n).x (F n).a + 1≤(R n).x (F n).b ∧
      (R n).x (F n).b + 1≤(R n).x (F n).c ∧ (R n).x (F n).c + 1≤(R n).x (F n).d) :=
    A.more m fun n k=>(R n).all.arena.gap _ ((R n).all.sub.subset k) _ ((R n).all.sub.subset k)
  have t := unit_near (a .A).2 (a .B).2 (A.more s fun _ g=>g.1)
  have r := unit_near (a .B).2 (a .C).2 (A.more s fun _ g=>g.2.1)
  have b := unit_near (a .C).2 (a .D).2 (A.more s fun _ g=>g.2.2)
  have p : 0<v .B-v .A := by grind
  have z : v .B-v .A≠0 := by grind
  have d : splitRatio v=c := by
    apply same_limit _ h rfl
    simp only [splitRatio,tau,ratio,Field.div_eq_mul_inv]
    exact ((a .C).2.sub (a .A).2).prod (((a .B).2.sub (a .A).2).inv z)
  refine ⟨v,⟨fun q=>(a q).2,t,r,b,d,?_⟩,fun q=>(a q).1⟩
  have eq : c*(v .B-v .A)=v .C-v .A := by
    rw [←d]
    exact Field.div_mul_cancel z
  apply Classical.byContradiction
  intro no
  have := OrderedRing.mul_le_mul_of_nonneg_right (show c≤1 by grind) (Std.le_of_lt p)
  grind

theorem one_of_three {t:K} {v:Role→K}
    (s:Sealed cp (extend R L seed) A z t)
    (g:Listed S L) (h:Person A R z v t) :
    let finite:=fun q=> Dep (Gen S [v q]) t
    (finite .A → ¬finite .B) ∧ (finite .A → ¬finite .C) ∧
    (finite .B → ¬finite .C) := by
  have a (q:Role) := known_below (seed:=extend R L seed)
    (known_x cp g (h.witnessed q)) t
  have b:=s.one h.high
  exact ⟨fun x y=>b.1 (a _ x) (a _ y),fun x y=>b.2.1 (a _ x) (a _ y),
    fun x y=>b.2.2 (a _ x) (a _ y)⟩


theorem powered (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) {S:K→Prop} (u:Aperture101.Trace.Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) :
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      ∀w,Person A R (path R z w) (v w) (a w) ∧
        (∀q,visible A S R z (v w q)) ∧ Sealed cp (extend R L seed) A (path R z w) (a w) ∧
        let dep:=fun q=> Dep (Gen S [v w q]) (a w)
        (dep .A → ¬dep .B) ∧ (dep .A → ¬dep .C) ∧ (dep .B → ¬dep .C) := by
  obtain ⟨z,a,y,o,x,h⟩ := shelter c bar cp l hd hb u gnd hp few other d
    (library_grows cp (extend R L seed))
  obtain ⟨v,b⟩ := Classical.axiomOfChoice fun w=>
    realize cp l o.active (o.live w) (o.close w) S (o.track w)
  exact ⟨z,a,v,y,o,x,fun w=>⟨(b w).1,(b w).2,h w, one_of_three (h w) ls (b w).1⟩⟩
end
end Aperture101.Meridian

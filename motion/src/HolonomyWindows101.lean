import HolonomyTriple101

/- All three opposite projected distances are allowed simultaneous
rescaling by a different factor per physical mark. -/
namespace Array101.Hol.Physical
open Lean.Grind Classical Aperture101 CapVal101 CapViewAD101 Local Three
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
open CapBall101 (convert)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S U : List V} {E G : List (Quad V)} {x y : V → K} {Z : Quad V → K × K}
  {slot : Quad V → V} {e f : Quad V} {m : Nat}

theorem locatedA (g : FrameGraph S E (point x y)) (sh : Shines E x y Z)
    (role : ∀ e : Quad V, (convert e).Uses (slot e))
    (go : G.Sublist E) (out : Outer S U G x y Z)
    (he : e ∈ G) (hf : f ∈ G) (eq : slot e = slot f)
    {z : Quad V} (hz : z ∈ E) (gt : earlier Z slot e z) (miss : ¬earlier Z slot f z) :
    z.a ∈ U := by
  apply Classical.byContradiction
  intro away
  obtain ⟨se,es⟩ := gt
  have sf := eq.symm.trans se
  have fs : (Z f).1 ≤ (Z z).1 := by unfold earlier at miss; grind
  have right := out z.a (g.g.vertices z hz).1 away
  have a := sh e (go.subset he) _ (role e)
  have b := sh f (go.subset hf) _ (role f)
  have c := sh z hz _ (role z)
  have d := sh z hz z.a (.inl rfl)
  rw [se] at a
  rw [sf] at b
  have e1 : (Z e).1*x z.a + (Z e).2 - y z.a =
      ((Z e).1 - (Z z).1)*(x z.a - x (slot z)) := by grind
  have f1 : (Z f).1*x z.a + (Z f).2 - y z.a =
      ((Z f).1 - (Z z).1)*(x z.a - x (slot z)) := by grind
  by_cases h : x (slot z) ≤ x z.a
  · have j := OrderedRing.mul_nonneg (show 0 ≤ (Z e).1 - (Z z).1 by grind)
      (show 0 ≤ x z.a - x (slot z) by grind)
    have k := OrderedRing.mul_nonneg (show 0 ≤ (Z z).1 - (Z f).1 by grind)
      (show 0 ≤ x z.a - x (slot z) by grind)
    have := right e he f hf (by grind)
    grind
  · have j := OrderedRing.mul_nonneg (show 0 ≤ (Z e).1 - (Z z).1 by grind)
      (show 0 ≤ x (slot z) - x z.a by grind)
    have k := OrderedRing.mul_nonneg (show 0 ≤ (Z z).1 - (Z f).1 by grind)
      (show 0 ≤ x (slot z) - x z.a by grind)
    have := right f hf e he (by grind)
    grind

theorem intervalA (g : FrameGraph S E (point x y)) (sh : Shines E x y Z)
    (role : ∀ e : Quad V, (convert e).Uses (slot e))
    (pw : ∀ p ∈ E, ∀ z ∈ E, slot p = slot z → p.a = z.a → p = z) (go : G.Sublist E) (out : Outer S U G x y Z)
    (he : e ∈ G) (hf : f ∈ G) (eq : slot e = slot f) :
    ordinal E Z slot e ≤ ordinal E Z slot f + U.length := by
  let q := fun z => earlier Z slot e z ∧ ¬ earlier Z slot f z
  let T := select E q
  have inj : (T.map Quad.a).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show T.Nodup from g.nd.filter _)
    intro p z hp hz ne same
    obtain ⟨mp,⟨a,_⟩,_⟩ := select_in hp
    obtain ⟨mz,⟨b,_⟩,_⟩ := select_in hz
    exact ne (pw p mp z mz (a.symm.trans b) same)
  have sub : T.map Quad.a ⊆ U := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,j,k⟩ := select_in hz
    exact locatedA g sh role go out he hf eq l j k
  have small : count E q ≤ U.length := by
    have b := inj.length_le_of_subset sub
    rw [List.length_map] at b
    exact b
  refine Nat.le_trans ?_ (Nat.add_le_add_left small _)
  unfold ordinal
  rw [count_total,count_total,count_total,← total_plus]
  refine total_mono _ ?_
  intro z _
  unfold yes q
  split <;> split <;> split <;> grind


def triple (E : List (Quad V)) (x : V → K) (Z : Quad V → K × K)
    (d : Quad V → K) (η : K) (k : Nat) :=
  ballots dots E (pa dots x d) (pb dots x d) (pc dots x d) η
    (ordinal E Z Quad.a) (ordinal E Z Quad.b) (ordinal E Z Quad.c) k

/-- Rank-local coincidence is sparse for every simultaneous positive
rescaling of the three coefficients of the affine dependence.
Every rank is computed before extraction, on the full marked family. -/
theorem Cages.localTriple (c : Cages V K) (bar : Barrier V K) (cp : Supremum K)
    (J : Nat) (hj : 0 < J) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ η : K, 0 < η ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ d : Quad V → K, (∀ e ∈ E, 0 < d e) → ∀ k ≥ m,
        J * triple E x Z d η k ≤ (4*k)^3 * S.length^2 := by
  obtain ⟨N,hN⟩ := fine c.pick bar cp (6144*J) (by omega)
  let m := 24*J*N+16
  have m0 : 16 ≤ m := by unfold m; omega
  refine ⟨16*m,?_⟩
  intro R rp
  obtain ⟨δ,dp,ban⟩ := hN R rp
  obtain ⟨θ,tp,sm,prec⟩ := tolerance dp rp
  obtain ⟨η,ep,te⟩ := scale_down (show (0:K) < 3 by grind) tp
  have et : 3*η = θ := by grind
  refine ⟨η,ep,?_⟩
  intro S E x y Z n g t sh gap bound d pos k large
  have a : ∀ e : Quad V, (convert e).Uses e.a := fun _ => .inl rfl
  have b : ∀ e : Quad V, (convert e).Uses e.b := fun _ => .inr (.inl rfl)
  have z : ∀ e : Quad V, (convert e).Uses e.c := fun _ => .inr (.inr (.inl rfl))
  apply Three.limit (r:=dots) (fun e he => (good gap pos e he).1)
    (fun e he => (good gap pos e he).2.1) (fun e he => (good gap pos e he).2.2)
    g.nd (by omega) (ordClear g sh a) (ordClear g sh b) (ordClear g sh z)
    (Std.le_of_lt ep) (by grind)
  intro l sub dense qa qb qc
  rw [et] at qa qb qc
  have g' := g.restrict (List.Sublist.refl _) sub (fun e he => g.g.vertices _ (sub.subset he))
  obtain ⟨U,G,us,gl,gu,tu,size,lo,dense',out⟩ := c g' t (Z:=Z)
    (fun _ h => sh _ (sub.subset h)) dense m0 (by omega)
  have floor : N ≤ U.length := by
    apply Nat.le_of_not_gt
    intro small
    have upper := Nat.le_of_lt small
    have d : 1 ≤ 24*J := by omega
    have b := Nat.mul_le_mul_right N d
    rw [Nat.one_mul] at b
    have s0 : U.length < m := by unfold m; omega
    have s1 : 24*J*U.length < m := by
      have c := Nat.mul_le_mul_left (24*J) upper
      unfold m; omega
    have f := Nat.mul_lt_mul_of_lt_of_le s1 (Nat.le_of_lt s0) (by omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at f
    omega
  have ge := gl.trans sub
  have ge := gl.trans sub
  have hA : Smooth G (pa dots x d) θ dots.A := by
    intro e he f hf eq
    have h := interval_bound g sh a (sides g).1 ge out he hf eq
    have j := interval_bound g sh a (sides g).1 ge out hf he eq.symm
    exact qa _ (gl.subset he) _ (gl.subset hf) eq
      ⟨Nat.le_trans h (Nat.add_le_add_left (Nat.le_trans size large) _),
       Nat.le_trans j (Nat.add_le_add_left (Nat.le_trans size large) _)⟩
  have hB : Smooth G (pb dots x d) θ dots.B := by
    intro e he f hf eq
    have h := interval_bound g sh b (sides g).2.1 ge out he hf eq
    have j := interval_bound g sh b (sides g).2.1 ge out hf he eq.symm
    exact qb _ (gl.subset he) _ (gl.subset hf) eq
      ⟨Nat.le_trans h (Nat.add_le_add_left (Nat.le_trans size large) _),
       Nat.le_trans j (Nat.add_le_add_left (Nat.le_trans size large) _)⟩
  have hC : Smooth G (pc dots x d) θ dots.C := by
    intro e he f hf eq
    have pr : ∀ p ∈ E, ∀ q ∈ E, p.c = q.c → p.a = q.a → p = q := by
      intro p hp q hq ce ae
      exact (sides g).1 _ hp _ hq ae ce
    have h := intervalA g sh z pr ge out he hf eq
    have j := intervalA g sh z pr ge out hf he eq.symm
    exact qc _ (gl.subset he) _ (gl.subset hf) eq
      ⟨Nat.le_trans h (Nat.add_le_add_left (Nat.le_trans size large) _),
       Nat.le_trans j (Nat.add_le_add_left (Nat.le_trans size large) _)⟩
  have bin : Bound dots G x (2*R) := by
    intro e he
    obtain ⟨u,_,v,_⟩ := gu.g.vertices e he
    change x e.c - x e.a ≤ _
    have a' := (bound _ (us.subset u)).1
    have c' := (bound _ (us.subset v)).2
    grind
  have narrow : Gap dots G x := fun _ e _ f => gap _ (ge.subset e) _ (ge.subset f)
  obtain ⟨w,fit⟩ := joint narrow (fun _ e => pos _ (ge.subset e)) (Std.le_of_lt tp)
    (by grind) hA hB hC
  apply ban floor gu tu (Z:=Z) (fun _ h => sh _ (ge.subset h)) narrow
    (fun _ h => bound _ (us.subset h)) dense'
  intro v y p q tr len
  exact (fit.four narrow bin (by grind) sm _ _ _ _ tr len).widen prec

end
end Array101.Hol.Physical

#print axioms Array101.Hol.Physical.intervalA
#print axioms Array101.Hol.Physical.Cages.localTriple

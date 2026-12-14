import HolonomyLocal101

/- The rank used in HolonomyLocal101 is the original, physical, per-stem
slope rank. Its window condition follows directly from the outside field
of Local101.Piece. No auxiliary sorting assumption on a thinned family. -/
namespace Array101.Hol.Physical
open Lean.Grind Classical Aperture101 CapVal101 CapViewAD101 Local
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

def earlier (Z : Quad V → K × K) (slot : Quad V → V) (e f : Quad V) :=
  slot e = slot f ∧ (Z f).1 < (Z e).1

def ordinal (E : List (Quad V)) (Z : Quad V → K × K) (slot : Quad V → V) (e : Quad V) :=
  count E (earlier Z slot e)

theorem before (he : e ∈ E) (q : slot e = slot f) (lt : (Z e).1 < (Z f).1) :
    ordinal E Z slot e < ordinal E Z slot f := by
  let singleton := fun z : Quad V => z = e
  have pos : 0 < count E singleton :=
    List.length_pos_of_mem (show e ∈ select E singleton from select_yes he rfl)
  have cmp : count E (earlier Z slot e) + count E singleton ≤ count E (earlier Z slot f) := by
    rw [count_total,count_total,count_total,← total_plus]
    refine total_mono _ ?_
    intro j _
    unfold yes earlier singleton
    split <;> split <;> split <;> grind
  unfold ordinal
  omega

theorem ordClear (g : FrameGraph S E (point x y)) (sh : Shines E x y Z)
    (role : ∀ e : Quad V, (convert e).Uses (slot e)) : Clear E slot (ordinal E Z slot) := by
  intro e he f hf eq ranks
  have almost : (Z e).1 = (Z f).1 := by
    have l : ¬(Z f).1 < (Z e).1 := by
      intro k
      have := before hf eq.symm k
      omega
    have r : ¬(Z e).1 < (Z f).1 := by
      intro k
      have := before he eq k
      omega
    grind
  have ha := sh e he _ (role e)
  have hb := sh f hf _ (role f)
  rw [eq,almost] at ha
  have lines : Z e = Z f := Prod.ext almost (by grind)
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,ci,off⟩ := g.apart e he f hf ne
  apply off
  rw [coord_expr,sh e he _ ci,sh f hf f.a (.inl rfl),sh f hf f.b (.inr (.inl rfl)),lines]
  grind

def Outer (S U : List V) (G : List (Quad V)) (x y : V → K) (Z : Quad V → K × K) :=
  ∀ i ∈ S, i ∉ U → ∀ e ∈ G, ∀ f ∈ G,
    y i ≤ (Z e).1*x i + (Z e).2 → y i < (Z f).1*x i + (Z f).2

theorem located (g : FrameGraph S E (point x y)) (sh : Shines E x y Z)
    (role : ∀ e : Quad V, (convert e).Uses (slot e))
    (go : G.Sublist E) (out : Outer S U G x y Z)
    (he : e ∈ G) (hf : f ∈ G) (eq : slot e = slot f)
    {z : Quad V} (hz : z ∈ E) (gt : earlier Z slot e z) (miss : ¬earlier Z slot f z) :
    z.c ∈ U := by
  apply Classical.byContradiction
  intro away
  obtain ⟨se,es⟩ := gt
  have sf := eq.symm.trans se
  have fs : (Z f).1 ≤ (Z z).1 := by unfold earlier at miss; grind
  have right := out z.c (g.g.vertices z hz).2.2.1 away
  have a := sh e (go.subset he) _ (role e)
  have b := sh f (go.subset hf) _ (role f)
  have c := sh z hz _ (role z)
  have d := sh z hz z.c (.inr (.inr (.inl rfl)))
  rw [se] at a
  rw [sf] at b
  have e1 : (Z e).1*x z.c + (Z e).2 - y z.c =
      ((Z e).1 - (Z z).1)*(x z.c - x (slot z)) := by grind
  have f1 : (Z f).1*x z.c + (Z f).2 - y z.c =
      ((Z f).1 - (Z z).1)*(x z.c - x (slot z)) := by grind
  by_cases h : x (slot z) ≤ x z.c
  · have j := OrderedRing.mul_nonneg (show 0 ≤ (Z e).1 - (Z z).1 by grind)
      (show 0 ≤ x z.c - x (slot z) by grind)
    have k := OrderedRing.mul_nonneg (show 0 ≤ (Z z).1 - (Z f).1 by grind)
      (show 0 ≤ x z.c - x (slot z) by grind)
    have := right e he f hf (by grind)
    grind
  · have j := OrderedRing.mul_nonneg (show 0 ≤ (Z e).1 - (Z z).1 by grind)
      (show 0 ≤ x (slot z) - x z.c by grind)
    have k := OrderedRing.mul_nonneg (show 0 ≤ (Z z).1 - (Z f).1 by grind)
      (show 0 ≤ x (slot z) - x z.c by grind)
    have := right f hf e he (by grind)
    grind

theorem interval_bound (g : FrameGraph S E (point x y)) (sh : Shines E x y Z)
    (role : ∀ e : Quad V, (convert e).Uses (slot e))
    (pw : PairWise dots E slot) (go : G.Sublist E) (out : Outer S U G x y Z)
    (he : e ∈ G) (hf : f ∈ G) (eq : slot e = slot f) :
    ordinal E Z slot e ≤ ordinal E Z slot f + U.length := by
  let q := fun z => earlier Z slot e z ∧ ¬ earlier Z slot f z
  let T := select E q
  have inj : (T.map Quad.c).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (show T.Nodup from g.nd.filter _)
    intro p z hp hz ne same
    obtain ⟨mp,⟨a,_⟩,_⟩ := select_in hp
    obtain ⟨mz,⟨b,_⟩,_⟩ := select_in hz
    exact ne (pw p mp z mz (a.symm.trans b) same)
  have sub : T.map Quad.c ⊆ U := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,j,k⟩ := select_in hz
    exact located g sh role go out he hf eq l j k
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

def Cages (V K : Type) [Field K] [LE K] [LT K] :=
  ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K} {m D : Nat},
  FrameGraph S E (point x y) → ThinLines S (point x y) → Shines E x y Z →
  S.length^2 ≤ D*E.length → 16 ≤ m → m ≤ S.length →
  ∃ U : List V, ∃ F : List (Quad V), U.Sublist S ∧ F.Sublist E ∧
    FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
    U.length ≤ 16*m ∧ m^2 ≤ 24*D*U.length^2 ∧ U.length^2 ≤ 6144*D*F.length ∧
    Outer S U F x y Z

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Cages.pick (c : Cages V K) : Pick V K := by
  intro S E x y Z m D g t sh dense hm hl
  obtain ⟨U,F,p,q,a,b,h,u,v,_⟩ := c g t sh dense hm hl
  exact ⟨U,F,p,q,a,b,h,u,v⟩

theorem Cages.localize (c : Cages V K) : Localize V K ordinal := by
  intro S E x y Z g t sh
  have a : ∀ e : Quad V, (convert e).Uses e.a := fun _ => .inl rfl
  have b : ∀ e : Quad V, (convert e).Uses e.b := fun _ => .inr (.inl rfl)
  refine ⟨ordClear g sh a,ordClear g sh b,?_⟩
  intro l J m sub dense hm hl
  have g' := g.restrict (List.Sublist.refl _) sub (fun e he => g.g.vertices _ (sub.subset he))
  obtain ⟨U,G,u,p,v,s,small,lo,hi,out⟩ := c g' t (Z:=Z)
    (fun _ e => sh _ (sub.subset e)) dense hm hl
  refine ⟨U,G,u,p,v,s,lo,hi,?_,?_⟩
  · intro e he f hf eq
    have k := interval_bound g sh a (sides g).1 (p.trans sub) out he hf eq
    have j := interval_bound g sh a (sides g).1 (p.trans sub) out hf he eq.symm
    exact ⟨by omega,by omega⟩
  · intro e he f hf eq
    have k := interval_bound g sh b (sides g).2.1 (p.trans sub) out he hf eq
    have j := interval_bound g sh b (sides g).2.1 (p.trans sub) out hf he eq.symm
    exact ⟨by omega,by omega⟩

theorem Cages.forbid (c : Cages V K) (bar : Barrier V K) (cp : Supremum K)
    (J : Nat) (hj : 0 < J) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ η : K, 0 < η ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ w : V → K, (∀ i, 0 < w i) → ∀ k ≥ m,
        J * contacts dots E x w η (ordinal E Z Quad.a) (ordinal E Z Quad.b) k ≤
          (4*k)^2 * S.length^2 :=
  microscopic c.pick bar cp c.localize J hj

end
end Array101.Hol.Physical

#print axioms Array101.Hol.Physical.ordClear
#print axioms Array101.Hol.Physical.interval_bound
#print axioms Array101.Hol.Physical.Cages.forbid


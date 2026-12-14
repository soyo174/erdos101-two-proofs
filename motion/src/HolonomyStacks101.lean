import HolonomyQuartic101
import ApertureSequence101

/- Interface with the actual extracted ordered-frame language, keeping the
two pieces of the supplied proof requiring Mathlib separate and explicit. -/
namespace Array101.Hol.Physical
open Lean.Grind Classical Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S U : List V} {E F : List (Quad V)} {x y : V → K} {Z : Quad V → K × K}
  {m D : Nat} {R δ : K}

/-- Proved from Local101.extract, restricted to the fields actually used. -/
def Pick (V K : Type) [Field K] :=
  ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K} {m D : Nat},
  FrameGraph S E (point x y) → ThinLines S (point x y) → Shines E x y Z →
  S.length^2 ≤ D*E.length → 16 ≤ m → m ≤ S.length →
  ∃ U : List V, ∃ F : List (Quad V), U.Sublist S ∧ F.Sublist E ∧
    FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
    U.length ≤ 16*m ∧ m^2 ≤ 24*D*U.length^2 ∧ U.length^2 ≤ 6144*D*F.length

/-- The only area-descent interface. Independent of the M-scale extraction. -/
def Barrier (V K : Type) [Field K] [LE K] :=
  ∀ D : Nat, 0 < D → ∃ N : Nat, ∀ m ≥ N,
  ∀ (U : List V) (F : List (Quad V)) (x y : V → K),
    FrameGraph U F (point x y) → ThinLines U (point x y) →
    U.length ≤ 16*m → m^2 ≤ 24*D*F.length → ¬Hereditary dots U F K

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem spread (thin : ThinLines U (point x y)) (w : List V) (nd : w.Nodup)
    (sub : w ⊆ U) (many : 5 ≤ w.length) : Spread w x y := by
  intro l
  apply Classical.byContradiction
  intro miss
  have cover (i : V) (hi : i ∈ w) : On x y l i :=
    Classical.byContradiction fun no => miss ⟨i,hi,no⟩
  cases w with
  | nil => simp at many
  | cons i w =>
    cases w with
    | nil => simp at many
    | cons j w =>
      have hi : i ∈ i::j::w := by simp
      have hj : j ∈ i::j::w := by simp
      have ne : i ≠ j := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
      have count := thin i (sub hi) j (sub hj) ne
      rw [pop_filter] at count
      apply (show ¬ (i::j::w).length ≤ 4 by omega)
      refine Nat.le_trans (List.Nodup.length_le_of_subset nd ?_) count
      intro k hk
      refine List.mem_filter.mpr ⟨sub hk,?_⟩
      have a := cover i hi
      have b := cover j hj
      have c := cover k hk
      unfold On at a b c
      have z : orient3 (point x y k) (point x y i) (point x y j) = 0 := by
        rw [coord_expr,a,b,c]
        grind
      simp [z]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sides (g : FrameGraph S E (point x y)) :
    PairWise dots E dots.A ∧ PairWise dots E dots.B ∧ E.length ≤ S.length^2 := by
  have ac : PairWise dots E dots.A := by
    intro e he f hf a c
    change e.a = f.a at a
    change e.c = f.c at c
    exact g.uq _ he _ hf (e.a,e.c) (by simp [CapAD101.edges]) (by simp [CapAD101.edges,a,c])
  have bc : PairWise dots E dots.B := by
    intro e he f hf b c
    change e.b = f.b at b
    change e.c = f.c at c
    exact g.uq _ he _ hf (e.b,e.c) (by simp [CapAD101.edges]) (by simp [CapAD101.edges,b,c])
  refine ⟨ac,bc,?_⟩
  have u := cover S E Quad.a (fun _ => True) (fun e he => (g.g.vertices _ he).1)
  have hi : E.length = count E (fun _ => True) := by simp [count_total,yes,total_flat]
  rw [hi,Nat.pow_two]
  refine Nat.le_trans u (total_le _ _ _ ?_)
  intro i _
  exact Nat.le_trans (count_mono E (fun _ _ h => h.2))
    (centered_limit (r:=dots) g.nd g.g.vertices ac (.refl _) i)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem get_hub (g : FrameGraph S E (point x y))
    (dense : S.length^2 ≤ D*E.length) (p : 0 < S.length) (big : price D ≤ S.length) :
    ∃ F, F.Sublist E ∧ Fan dots F ∧ S.length^2 ≤ price D * F.length := by
  have ac := (sides g).1
  have h := hub_mass g.nd (r:=dots) g.g.vertices ac p dense
  have non : 0 < count S (hub dots S E (4*D)) := by
    by_cases z : count S (hub dots S E (4*D)) = 0
    · rw [z,Nat.mul_zero] at h; omega
    · omega
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil (select S (hub dots S E (4*D)))
    (List.ne_nil_of_length_pos non)
  have rich := fan_lower g.nd (r:=dots) g.g.vertices ac (select_in m).2 big
  let any := fun e => ∃ f, Over dots E u f e
  let L := select E any
  refine ⟨L,List.filter_sublist,⟨u,?_⟩,Nat.le_trans rich
    (Nat.mul_le_mul_left _ (count_mono (q:=any) E (fun _ _ q => q.2)))⟩
  intro e he
  obtain ⟨_,f,hf,af,cf⟩ := select_in he
  exact ⟨f,select_yes hf ⟨f,hf,af,rfl⟩,af,cf⟩


def expense (D : Nat) := D * price (6144*D)
def Live (K : Type) [Field K] (D m : Nat) (U : List V) (F : List (Quad V)) :=
  ∃ x y : V → K, FrameGraph U F (point x y) ∧ ThinLines U (point x y) ∧
    U.length ≤ 16*m ∧ m^2 ≤ 24*D*F.length

theorem threshold (bar : Barrier V K) (cp : Supremum K) (D : Nat) (hd : 0 < D) :
    ∃ M : Nat, ∀ m ≥ M, ∀ R : K, 0 < R → ∃ δ : K, 0 < δ ∧
      ∀ (U : List V) (F : List (Quad V)), Live K D m U F → Fan dots F →
        ¬Patch dots U F R δ := by
  obtain ⟨M,hM⟩ := bar D hd
  refine ⟨M,?_⟩
  intro m hm R rp
  apply Classical.byContradiction
  intro no
  have run (ε : K) (ep : 0 < ε) :
      ∃ (U : List V) (F : List (Quad V)), Live K D m U F ∧ Fan dots F ∧
        Ground dots U F ∧ U.length ≤ 16*m ∧ F.length ≤ (16*m)^2 ∧ Patch dots U F R ε := by
    apply Classical.byContradiction
    intro bad
    refine no ⟨ε,ep,?_⟩
    intro U F live hub patch
    obtain ⟨x,y,g,t,hi,cost⟩ := live
    exact bad ⟨_,_,⟨x,y,g,t,hi,cost⟩,hub,g.g.vertices,hi,
      Nat.le_trans (sides g).2.2 (Nat.pow_le_pow_left hi _),patch⟩
  obtain ⟨U,F,⟨x,y,g,t,hi,cost⟩,_,_,all⟩ := extract4 cp rp (16*m) (Live K D m) run
  exact hM m hm U F x y g t hi cost all

theorem fine (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    (D : Nat) (hd : 0 < D) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ δ : K, 0 < δ ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
      m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        S.length^2 ≤ D*E.length → ¬Four dots E x δ := by
  have dp : 0 < price (6144*D) := by
    unfold price
    exact Nat.mul_pos (by decide)
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hd)))
  obtain ⟨M,hM⟩ := threshold bar cp (expense D) (Nat.mul_pos hd dp)
  let m := M + 24*D*price (6144*D) + 16
  have m0 : 16 ≤ m := by unfold m; omega
  refine ⟨m,?_⟩
  intro R rp
  obtain ⟨δ,ep,ban⟩ := hM m (by unfold m; omega) R rp
  refine ⟨δ,ep,?_⟩
  intro S E x y Z large g t sh gap bx dense four
  obtain ⟨U,A,us,ae,ga,tu,hi,lo,big⟩ := take g t sh dense m0 large
  have floor : price (6144*D) ≤ U.length := by
    apply Nat.le_of_not_gt
    intro small
    have upper : U.length ≤ price (6144*D) := Nat.le_of_lt small
    have d : 1 ≤ 24*D := by omega
    have s0 : U.length < m := by
      have b := Nat.mul_le_mul_right (price (6144*D)) d
      rw [Nat.one_mul] at b
      unfold m; omega
    have s1 : 24*D*U.length < m := by
      have b := Nat.mul_le_mul_left (24*D) upper
      unfold m; omega
    have b := Nat.mul_lt_mul_of_lt_of_le s1 (Nat.le_of_lt s0) (by omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at b
    omega
  obtain ⟨T,ta,hub,rich⟩ := get_hub ga big (by omega) floor
  have gc := ga.restrict (List.Sublist.refl _) ta (fun _ he => ga.g.vertices _ (ta.subset he))
  have priceT : m^2 ≤ 24*expense D*T.length := by
    have z := Nat.le_trans lo (Nat.mul_le_mul_left _ rich)
    simpa only [expense,Nat.mul_assoc] using z
  have te := ta.trans ae
  refine ban U T ⟨x,y,gc,tu,hi,priceT⟩ hub
    ⟨x,y,fun _ he _ hf => gap _ (te.subset he) _ (te.subset hf),
      fun _ hi => bx _ (us.subset hi),spread tu,?_,fun _ _ _ _ tr => four _ _ _ _ (tr.mono te.subset)⟩
  intro e he
  have on := sh _ (te.subset he)
  have a : On x y (Z e) e.a := on _ (.inl rfl)
  have b : On x y (Z e) e.b := on _ (.inr (.inl rfl))
  have c : On x y (Z e) e.c := on _ (.inr (.inr (.inl rfl)))
  have d : On x y (Z e) e.d := on _ (.inr (.inr (.inr rfl)))
  exact ⟨Cross.of_on a b c,Cross.of_on a b d⟩


theorem tolerance (dp : 0 < δ) (rp : 0 < R) :
    ∃ η : K, 0 < η ∧ 3*η ≤ 1 ∧ 15*(3*η)*(2*R)^4 ≤ δ := by
  have l : 0 < (2*R)^4 := by
    have h : 0 < 2*R := by grind
    have p := OrderedRing.mul_pos h h
    have q := OrderedRing.mul_pos p p
    grind
  have big : 0 < 45*(2*R)^4 + 3*δ := by grind
  obtain ⟨η,ep,eq⟩ := scale_down big dp
  have y := OrderedRing.mul_pos ep l
  have z := OrderedRing.mul_pos ep dp
  refine ⟨η,ep,?_,by grind⟩
  by_cases small : 3*η ≤ 1
  · exact small
  · have := OrderedRing.mul_lt_mul_of_pos_right (show 1 < 3*η by grind) dp
    grind

theorem noAgreement (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    (J : Nat) (hj : 0 < J) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ η : K, 0 < η ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ w : V → K, (∀ i, 0 < w i) → J * agreement dots S E x w η ≤ S.length^4 := by
  obtain ⟨m,step⟩ := fine take bar cp J hj
  refine ⟨m,?_⟩
  intro R rp
  obtain ⟨δ,dp,ban⟩ := step _ rp
  obtain ⟨η,ep,small,precision⟩ := tolerance dp rp
  refine ⟨η,ep,?_⟩
  intro S E x y Z n g t sh gap bound w wp
  have bin : Bound dots E x (2*R) := by
    intro e he
    obtain ⟨a,_,c,_⟩ := g.g.vertices e he
    change x e.c - x e.a ≤ _
    have lo := (bound _ a).1
    have hi := (bound _ c).2
    grind
  obtain ⟨ac,bc,_⟩ := sides g
  refine agreement_cap S J gap bin wp ac bc (Std.le_of_lt ep) small precision ?_
  intro F sub dense
  have g' := g.restrict (List.Sublist.refl _) sub (fun e he => g.g.vertices e (sub.subset he))
  exact ban n g' t (Z:=Z) (fun e he => sh e (sub.subset he))
    (fun _ a _ b => gap _ (sub.subset a) _ (sub.subset b)) bound dense

theorem rectangles_at_scale (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    (D : Nat) (hd : 0 < D) :
    ∃ m : Nat, ∀ R : K, 0 < R → ∃ η : K, 0 < η ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        S.length^2 ≤ D*E.length →
        6*S.length^4 ≤ (4*D)*(8*price D)^2 * total S (rectangles dots E x η) := by
  have dp : 0 < price D := by
    unfold price
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hd))
  obtain ⟨m,step⟩ := noAgreement take bar cp ((8*price D)^3)
    (Nat.pow_pos (Nat.mul_pos (by decide) dp))
  refine ⟨m+price D,?_⟩
  intro R rp
  obtain ⟨η,ep,rare⟩ := step R rp
  refine ⟨η,ep,?_⟩
  intro S E x y Z n g t sh gap bound dense
  obtain ⟨ac,bc,_⟩ := sides g
  exact quartic gap (Std.le_of_lt ep) D g.nd g.g.vertices ac bc dense (by omega)
    (by omega) (rare (by omega) g t sh gap bound)

def Tilted (V K : Type) [Field K] [LE K] [LT K] :=
  ∃ (D A : Nat) (η : K), 0 < D ∧ 0 < A ∧ 0 < η ∧ ∀ m : Nat,
    ∃ (l : List V) (u : List (Quad V)) (x y : V → K) (Z : Quad V → K × K),
      m ≤ l.length ∧ l.length^2 ≤ D*u.length ∧
      FrameGraph l u (point x y) ∧ ThinLines l (point x y) ∧
      Shines u x y Z ∧ Gap dots u x ∧ (∀ i ∈ l, Box (A:K) (x i)) ∧
      6*l.length^4 ≤ (4*D)*(8*price D)^2 * total l (rectangles dots u x η)

theorem from_stacks (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    (supply : Net.Stacks V K) : Tilted V K := by
  obtain ⟨D,A,dp,ap,h⟩ := supply
  obtain ⟨N,run⟩ := rectangles_at_scale take bar cp D dp
  have a : 0 < (A:K) := by
    have step : ∀ n : Nat, 0 ≤ (n:K) := by
      intro n
      induction n with
      | zero => rw [Semiring.natCast_zero]; exact Std.le_refl _
      | succ n ih => rw [Semiring.natCast_succ]; grind
    cases A with
    | zero => omega
    | succ n => rw [Semiring.natCast_succ]; have := step n; grind
  obtain ⟨η,ep,many⟩ := run A a
  refine ⟨D,A,η,dp,ap,ep,?_⟩
  intro m
  obtain ⟨s,t,x,y,Z,n,d,g,l,sh,gap,bx⟩ := h (N+m)
  exact ⟨s,t,x,y,Z,by omega,d,g,l,sh,gap,bx,many (by omega) g l sh gap bx d⟩

theorem from_inputs {I : Type} (take : Pick V K) (bar : Barrier V K) (cp : Supremum K)
    (supply : Net.Inputs V I K) : Tilted V K :=
  from_stacks take bar cp (Net.infinitely_many supply)

end
end Array101.Hol.Physical

#print axioms Array101.Hol.Physical.spread
#print axioms Array101.Hol.Physical.noAgreement
#print axioms Array101.Hol.Physical.rectangles_at_scale
#print axioms Array101.Hol.Physical.from_inputs

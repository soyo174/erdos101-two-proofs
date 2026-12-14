import PaletteTiles101

/- Finite ledger version of the simultaneous extraction. It requires one
pair of integer-valued stamps per actual mark AND per unmarked A×B meeting.
The dyadic grids, all quotas and their common positive rate are outputs. -/
namespace Array101.Palette.Scale.Tile
open Classical
noncomputable section
variable {V M T : Type} {s : List V} {R E : List M} {L : List T}
  {a b : M → V} {x y : M → Nat} {host : M → T}
  {X : Book V M T} {w : M → Point} {f : V × V → Point}
  {C D l J j k t i p q m n : Nat}

theorem pair_bound (nd : E.Nodup) (h : Unique E a b)
    (key : ∀ e∈E, a e∈s ∧ b e∈s) : E.length ≤ s.length * s.length := by
  let g := fun i => (a i,b i)
  have sub : E.map g ⊆ RankGrid.pairs s s := by
    intro v hv
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hv
    exact List.mem_flatMap.mpr ⟨a e,(key e m).1,List.mem_map.mpr ⟨b e,(key e m).2,rfl⟩⟩
  have clean (A : List M) (hc : A ⊆ E) (n : A.Nodup) : (A.map g).Nodup := by
    induction A with
    | nil => simp
    | cons i l ih =>
      obtain ⟨ne,cl⟩ := List.nodup_cons.mp n
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (fun _ t=>hc (List.mem_cons_of_mem _ t)) cl⟩
      intro v
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp v
      have z := List.mem_cons_of_mem i hj
      exact ne (h j (hc z) i (hc List.mem_cons_self) (congrArg Prod.fst eq)
        (congrArg Prod.snd eq) ▸ hj)
  have z := (clean E (List.Subset.refl _) nd).length_le_of_subset sub
  rw [List.length_map,RankGrid.size_pairs] at z
  exact z

theorem flat_sub {U : List T} (s : U.Sublist L) (f : T → List M) :
    (U.flatMap f).Sublist (L.flatMap f) := by
  induction s with
  | slnil => simp
  | cons i _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons i _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ih.append_left _

theorem Near.mono {x y : Point} (m : i≤j) (h : Near i x y) : Near j x y := by
  unfold Near Close at *
  omega

theorem coin (c : 6≤C) (p : 0<l) (j : Nat) : 0<width C l j :=
  Nat.mul_pos (by have := tower c;have := pos c;omega) (level_pos p _)

theorem first (C l j : Nat) : width C l 0 ≤ width C l j :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.zero_le j)))

def levy (D : Nat) := 13*D*(D*D)

structure Ledger (X : Book V M T) (R : List M) (s : List V) (L : List T)
    (a b : M → V) (x y : M → Nat) (host : M → T)
    (w : M → Point) (f : V × V → Point) (C D l : Nat) : Prop where
  c : 6 ≤ C
  base : 0<l
  z : zeta C ≤ X.z
  den : X.D ≤ C
  pd : 0<D
  paid : levy D * levy D ≤ C
  large : stars C ≤ s.length
  reach : width C l 0 ≤ 2*s.length
  ample : s.length*s.length ≤ C*R.length
  clean : R.Nodup
  books : (L.flatMap X.rows).Sublist R
  size : ∀t∈L,24*C*l ≤ (X.sh t).length ∧ (X.sh t).length ≤ wide C*l
  slots : ∀e∈R, a e∈s ∧ b e∈s ∧ a e∈X.labels e ∧ b e∈X.labels e ∧
    x e≤C*s.length ∧ y e≤C*s.length ∧ host e∈L ∧ e∈X.rows (host e)
  unique : Unique R a b
  diam : ∀e∈R, ∀g∈R, host g = host e → a g = a e → x g ≤ x e + width C l 0
  inside : ∀t∈L, ∀e∈X.rows t, ∀g∈X.rows t, Near (width C l 0) (w e) (w g)
  speed : ∀e∈R, ∀g∈R, ∀r:Nat, 0<r →
    lane b y e r g = true ∨ lane a x e r g = true → Near (D*r) (w e) (w g)
  corners : ∀e∈R, ∀g∈R, ∀h∈R, ∀r:Nat, 0<r → Near r (w e) (w g) →
    Near r (w e) (w h) → Near (D*r) (w e) (f (a g,b h))
  load : ∀e∈R, ∀r:Nat, 0<r → ∃A:List V,A.length≤D*r ∧
    ∀g∈R, Near r (w e) (w g) → a g∈A ∧ b g∈A

def pedestal (C D l : Nat) := D*D*width C l 0

theorem Ledger.raised (p : Ledger X R s L a b x y host w f C D l) :
    0 < pedestal C D l :=
  Nat.mul_pos (Nat.mul_pos p.pd p.pd) (coin p.c p.base _)

theorem length (C D l j : Nat) : side (pedestal C D l) j = D*D*width C l j := by
  unfold side pedestal width level
  rw [Nat.pow_zero,Nat.mul_one]
  ac_rfl

variable {e : M}

theorem Ledger.place (p : Ledger X R s L a b x y host w f C D l) (he : e∈R) (j : Nat)
    (A : List M) (sub : A ⊆ R)
    (far : ∀h∈A, Near (12*side (pedestal C D l) j) (w e) (w h)) :
    ∃books : List T, A ⊆ books.flatMap X.rows ∧
      (books.flatMap X.rows).length ≤ C*(width C l j*width C l j) := by
  let d := side (pedestal C D l) j
  let u := width C l j
  let books := L.filter fun t=>decide (∃g∈A,g∈X.rows t)
  have keep := (flat_sub (U:=books) List.filter_sublist X.rows).trans p.books
  have dp : 0<d := side_pos p.raised j
  have hd : d = D*D*u := length _ _ _ _
  have hw : width C l 0 ≤ d := by
    rw [hd]
    exact Nat.le_trans (first _ _ _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.pd p.pd))
  refine ⟨books,?_,?_⟩
  · intro i hi
    have m := (p.slots i (sub hi)).2.2.2.2.2.2
    exact List.mem_flatMap.mpr ⟨host i,List.mem_filter.mpr
      ⟨m.1,decide_eq_true ⟨i,hi,m.2⟩⟩,m.2⟩
  obtain ⟨P,sz,cover⟩ := p.load _ he (13*d) (by omega)
  have key : ∀r∈books.flatMap X.rows, a r∈P ∧ b r∈P := by
    intro r hr
    apply cover r (keep.subset hr)
    obtain ⟨t,h,m⟩ := List.mem_flatMap.mp hr
    obtain ⟨ht,yes⟩ := List.mem_filter.mp h
    obtain ⟨g,hg,kg⟩ := of_decide_eq_true yes
    have near : Near (12*d+width C l 0) (w e) (w r) :=
      (far g hg).chain (p.inside t ht g kg r m)
    exact near.mono (by omega)
  have ht : Unique (books.flatMap X.rows) a b :=
    fun i u j v => p.unique i (keep.subset u) j (keep.subset v)
  have co : P.length ≤ levy D * u := by
    rw [hd] at sz
    unfold levy
    rw [show 13*D*(D*D)*u = D*(13*(D*D*u)) by ac_rfl]
    exact sz
  have h := Nat.le_trans (pair_bound (p.clean.sublist keep) ht key) (Nat.mul_le_mul co co)
  rw [show levy D*u*(levy D*u) = levy D*levy D*(u*u) by ac_rfl] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ p.paid)

theorem Ledger.orchard (p : Ledger X R s L a b x y host w f C D l)
    (top : 2*s.length ≤ width C l J ∧ width C l J ≤ 4*s.length) :
    Orchard X R s L (fleet w f X.labels p.raised J) a b x y host C l J := by
  have count : (fleet w f X.labels p.raised J).length = 4 := rfl
  have c := p.c
  refine ⟨c,p.base,p.z,p.den,by omega,p.large,top,p.ample,p.clean,p.books.length_le,
    p.size,p.slots,p.unique,p.diam,?_⟩
  intro e re h rh j hj mix
  by_cases big : j=J
  · subst j
    have cap := pair_bound p.clean p.unique (s:=s)
      (fun e m=>⟨(p.slots e m).1,(p.slots e m).2.1⟩)
    have fee : (L.flatMap X.rows).length ≤ C*(width C l J*width C l J) := by
      have hb : s.length≤width C l J := by omega
      exact Nat.le_trans (Nat.le_trans p.books.length_le cap)
        (Nat.le_trans (Nat.mul_le_mul hb hb) (Nat.le_mul_of_pos_left _ (by omega)))
    refine ⟨grid w f X.labels p.raised J (false,false),List.mem_map.mpr
      ⟨(false,false),by simp,rfl⟩,(0,0),L,rfl,?_,fee,?_,?_⟩
    · intro m hm
      have k := (p.slots m (List.mem_filter.mp hm).1).2.2.2.2.2.2
      exact List.mem_flatMap.mpr ⟨host m,k⟩
    · intro v _ _
      simp [grid,tile]
    · intro i _ q _
      simp [grid,tile]
  have eq : e=h := mix.resolve_right big
  subst h
  obtain ⟨G,m,d,r,put,cross,far⟩ := pack w f X.labels p.raised J j (by omega) (w e)
  obtain ⟨books,sub,size⟩ := p.place re j (G.site R (J-j) d) List.filter_sublist.subset
    (fun g hg=>far g (@of_decide_eq_true (G.rowCell (J-j) g = d) (Classical.propDecidable _) (List.mem_filter.mp hg).2))
  have u := coin c p.base j
  refine ⟨G,m,d,books,r,sub,size,?_,?_⟩
  · intro v hv e₀
    apply put
    rw [length,Nat.mul_assoc]
    exact (p.speed e re v hv _ u (by grind)).mono (Nat.le_mul_of_pos_left _ p.pd)
  intro g hg h hh
  apply cross
  rw [length,Nat.mul_assoc]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
  obtain ⟨i₁,i₂⟩ := List.mem_filter.mp hi
  obtain ⟨k₁,k₂⟩ := List.mem_filter.mp hk
  exact p.corners e re i i₁ k k₁ _ (Nat.mul_pos p.pd u)
    (p.speed e re i i₁ _ u (.inl i₂)) (p.speed e re k k₁ _ u (.inr k₂))

/-- All tests and all their exceptional sets may be chosen after the
retained centers, with no combined exceptional-count assumption. -/
theorem Ledger.extract (p : Ledger X R s L a b x y host w f C D l) :
    ∃Z : List M, Z.Sublist R ∧ s.length*s.length < rate C*Z.length ∧
      ∃Y : Tree X {e // e∈Z}, (∀e, Y.host e = host e.val) ∧
      ∀m∈Z, ∃e, m∈X.rows (Y.host e) := by
  obtain ⟨_,h₁,h₂⟩ := tall p.c p.base s.length p.reach
  exact (p.orchard ⟨h₁,h₂⟩).harvest

end
end Array101.Palette.Scale.Tile
#print axioms Array101.Palette.Scale.Tile.pair_bound
#print axioms Array101.Palette.Scale.Tile.Ledger.extract
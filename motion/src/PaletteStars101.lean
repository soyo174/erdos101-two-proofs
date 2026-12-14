import PaletteInvoice101
namespace Array101.Palette
open Classical
noncomputable section
variable {V M T : Type}

def lane (a : M → V) (o : M → Nat) (e : M) (u : Nat) (f : M) : Bool :=
  decide (a f = a e ∧ o f ≤ o e+u ∧ o e ≤ o f+u)

def Busy (a : M → V) (o : M → Nat) (F : List M) (B U : Nat) (e : M) : Prop :=
  ∀ u, u ≤ U → u ≤ B * (F.filter (lane a o e u)).length

variable {F R : List M} {a : M → V} {o : M → Nat} {B W U : Nat}

theorem split_count (F : List M) (p : M → Bool) :
    (F.filter p).length + (F.filter fun e => !(p e)).length = F.length := by
  rw [← List.length_append]
  exact (List.filter_append_perm p F).length_eq

/-- Leftmost failed center sweeps an interval; the remaining failed centers
have rank strictly beyond its right endpoint. Repeated rows are never needed. -/
theorem run (D : List M) (s : D ⊆ F) (nd : D.Nodup)
    (l : Nat) (L : l ≤ W+U)
    (ord : ∀ e∈D, l ≤ o e ∧ o e ≤ W)
    (i : V) (fix : ∀ e∈D, a e = i)
    (failed : ∀ e∈D, ¬ Busy a o F B U e) :
    B * D.length + l ≤ W+U := by
  by_cases z : D = []
  · simpa [z] using L
  have c : D.map o ≠ [] := by simp [z]
  obtain ⟨e,he,em⟩ := List.mem_map.mp (List.min_mem c)
  have lo (f) (hf : f∈D) : o e ≤ o f := by
    rw [em]
    exact List.min_le_of_mem (List.mem_map.mpr ⟨f,hf,rfl⟩)
  obtain ⟨u,ub,short⟩ : ∃ u, u≤U ∧ B * (F.filter (lane a o e u)).length < u := by
    apply Classical.byContradiction
    intro none
    exact failed e he fun u b => Nat.le_of_not_gt fun h => none ⟨u,b,h⟩
  let way := lane a o e u
  let next := D.filter (fun f => !(way f))
  have yes : way e = true := decide_eq_true ⟨rfl,by omega,by omega⟩
  have ep : e ∈ D.filter way := List.mem_filter.mpr ⟨he,yes⟩
  have v : (D.filter way).length + next.length = D.length := split_count D way
  have mem : next ⊆ D := List.filter_sublist.subset
  have dec : next.length < D.length := by
    have p := List.length_pos_of_mem ep
    omega
  have low (f) (hf : f∈next) : o e + u ≤ o f ∧ o f ≤ W := by
    have fd := mem hf
    have h := lo f fd
    refine ⟨?_,(ord f fd).2⟩
    have w := (List.mem_filter.mp hf).2
    by_cases r : o e+u ≤ o f
    · exact r
    have p : way f = true := decide_eq_true ⟨(fix f fd).trans (fix e he).symm,by omega,by omega⟩
    simp [p] at w
  have done := ord e he
  have m := run next (fun _ h=>s (mem h)) (nd.sublist List.filter_sublist)
    (o e+u) (by omega) low i (fun f h=>fix f (mem h)) (fun f h=>failed f (mem h))
  have cheap : B * (D.filter way).length < u :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((nd.sublist List.filter_sublist).length_le_of_subset (List.filter_subset way s))) short
  rw [←v,Nat.mul_add]
  omega
termination_by D.length
decreasing_by exact dec

theorem linear {V W : Type} {f : V → List W} {L : List V} {b : Nat}
    (p : ∀ i∈L, B * (f i).length ≤ b) :
    B * (L.flatMap f).length ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add (ih fun j hj=> p j (List.mem_cons_of_mem _ hj)) (p _ List.mem_cons_self)

theorem missed (nd : F.Nodup) (A : List V) (slots : ∀ e∈F, a e ∈ A)
    (w : ∀ e∈F, o e ≤ W) (B U : Nat) :
    B * (F.filter fun e=>decide (¬ Busy a o F B U e)).length ≤ A.length * (W+U) := by
  let g := fun i => F.filter (fun e=>decide (a e = i ∧ ¬ Busy a o F B U e))
  have z : F.filter (fun e=>decide (¬ Busy a o F B U e)) ⊆ A.flatMap g := by
    intro e he
    obtain ⟨e₀,e₁⟩ := List.mem_filter.mp he
    exact List.mem_flatMap.mpr ⟨a e,slots _ e₀,List.mem_filter.mpr
      ⟨e₀,decide_eq_true ⟨rfl,of_decide_eq_true e₁⟩⟩⟩
  refine Nat.le_trans (Nat.mul_le_mul_left B
    ((nd.sublist List.filter_sublist).length_le_of_subset z)) (linear ?_)
  intro i hi
  have mem : g i ⊆ F := List.filter_sublist.subset
  have good (e) (he : e∈g i) : a e = i ∧ ¬ Busy a o F B U e := of_decide_eq_true (List.mem_filter.mp he).2
  exact run (g i) mem (nd.sublist List.filter_sublist) 0 (Nat.zero_le _)
    (fun e h=>⟨Nat.zero_le _,w _ (mem h)⟩) i (fun e h=>(good e h).1) (fun e h=>(good e h).2)
def crowd (a : M → V) (host : M → T) (F : List M) (t : T) (i : V) : List M :=
  F.filter fun e => decide (host e = t ∧ a e = i)

def Shoot (a : M → V) (host : M → T) (F : List M) (k : Nat) (e : M) : Prop :=
  k ≤ (crowd a host F (host e) (a e)).length

theorem short {host : M → T} {L : List T} {s : T → List V}
    (nd : F.Nodup) (seen : ∀ e∈F, host e∈L ∧ a e∈s (host e)) (k : Nat) :
    (F.filter fun e=>decide (¬ Shoot a host F k e)).length ≤ (L.flatMap s).length * k := by
  let g := fun t i => if (crowd a host F t i).length < k then crowd a host F t i else []
  let d := fun t => (s t).flatMap (g t)
  have rate (t : T) : (d t).length ≤ (s t).length * k := by
    have m : 1 * (d t).length ≤ (s t).length * k := by
      apply linear
      intro i hi
      unfold g
      split <;> simp <;> omega
    simpa using m
  have v : (L.flatMap d).length ≤ (L.flatMap s).length * k := by
    clear seen
    induction L with
    | nil => simp
    | cons t r ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,Nat.add_mul]
      exact Nat.add_le_add (rate t) ih
  refine Nat.le_trans ((nd.sublist List.filter_sublist).length_le_of_subset ?_) v
  intro e he
  obtain ⟨e₀,e₁⟩ := List.mem_filter.mp he
  have e₂ : ¬ Shoot a host F k e := of_decide_eq_true e₁
  have lt : (crowd a host F (host e) (a e)).length < k := Nat.lt_of_not_ge e₂
  have h := seen e e₀
  refine List.mem_flatMap.mpr ⟨host e,h.1,List.mem_flatMap.mpr ⟨a e,h.2,?_⟩⟩
  rw [show g (host e) (a e) = crowd a host F (host e) (a e) from if_pos lt]
  exact List.mem_filter.mpr ⟨e₀,decide_eq_true ⟨rfl,rfl⟩⟩

def Core (a b : M → V) (x y : M → Nat) (host : M → T) (F : List M)
    (B U k : Nat) (e : M) : Prop :=
  Busy a x F B U e ∧ Busy b y F B U e ∧ Shoot a host F k e

theorem active {M : Type} {V₁ : Type} {t : List M} (f : M → List V₁)
    (nd : t.Nodup) (clean : ∀ e∈t, (f e).Nodup) :
    (t.flatMap fun e => (f e).map (e,·)).Nodup := by
  induction t with
  | nil => simp
  | cons i s ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,ih q (fun a h=>clean a (List.mem_cons_of_mem _ h)),?_⟩
    · exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) (clean i List.mem_cons_self)
    intro e he g hg eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,hx,k⟩ := List.mem_flatMap.mp hg
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp k
    have w : i = x := congrArg Prod.fst eq
    exact p (w.symm ▸ hx)

theorem popular {t : List M} {s : List V} {f : M → List V} {k n : Nat}
    (nd : t.Nodup) (inside : ∀ e∈t, (f e).Nodup ∧ f e ⊆ s ∧ k ≤ (f e).length)
    (plenty : s.length * n < t.length * k) :
    ∃ i∈s, ∃ l : List M, l.Sublist t ∧ n < l.length ∧ ∀ e∈l, i∈f e := by
  let d := fun i => t.filter (fun e => decide (i∈f e))
  apply Classical.byContradiction
  intro no
  have small (i) (hi : i∈s) : (d i).length ≤ n := by
    apply Nat.le_of_not_gt
    intro big
    exact no ⟨i,hi,d i,List.filter_sublist,big,fun e h=>of_decide_eq_true (List.mem_filter.mp h).2⟩
  let g := fun i => (d i).map fun e => (e,i)
  have free : (s.flatMap g).length ≤ s.length*n := by
    have b := linear (B:=1) (L:=s) (f:=g) (b:=n) (fun i hi => by
      rw [Nat.one_mul,List.length_map]
      exact small i hi)
    simpa using b
  have sub : (t.flatMap fun e => (f e).map (e,·)) ⊆ s.flatMap g := by
    intro p hp
    obtain ⟨e,he,r⟩ := List.mem_flatMap.mp hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp r
    exact List.mem_flatMap.mpr ⟨v,(inside e he).2.1 hv,List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨he,decide_eq_true hv⟩,rfl⟩⟩
  have done := Nat.le_trans ((active f nd (fun e h=> (inside e h).1)).length_le_of_subset sub) free
  have lo (l : List M) (a : l ⊆ t) : l.length * k ≤ (l.flatMap fun e => (f e).map (e,·)).length := by
    induction l with
    | nil => simp
    | cons i s ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,List.length_map,Nat.add_comm]
      exact Nat.add_le_add (inside i (a List.mem_cons_self)).2.2 (ih fun j h => a (List.mem_cons_of_mem i h))
  exact Nat.not_lt_of_ge (Nat.le_trans (lo t (List.Subset.refl _)) done) plenty

def neighbors (F : List M) (a b : M → V) (o : M → Nat) (e : M) (u : Nat) :=
  (F.filter (lane a o e u)).map b

theorem pick {a b : M → V} {x y : M → Nat} {host : M → T} {L : List T}
    {s : List V} {sh : T → List V} {k n : Nat}
    (f : F.Nodup)
    (slots : ∀ e∈F, a e∈s ∧ b e∈s ∧ x e ≤ W ∧ y e ≤ W ∧ host e∈L ∧ a e∈sh (host e))
    (unique : ∀ e∈F, ∀ g∈F, a e = a g → b e = b g → e = g)
    (bp : 0 < B)
    (big : 6 * (s.length * (W+U)) ≤ B*F.length)
    (seeds : 6 * ((L.flatMap sh).length * k) ≤ F.length)
    (many : 2 * (s.length * n) < F.length * (U/B)) :
    ∃ i∈s, ∃ Z : List M, Z.Sublist F ∧ n < Z.length ∧
      ∀ e∈Z, Core a b x y host F B U k e ∧ i∈neighbors F a b x e U := by
  let good := fun e=>decide (Core a b x y host F B U k e)
  let A := F.filter fun e=>decide (¬ Busy a x F B U e)
  let D := F.filter fun e=>decide (¬ Busy b y F B U e)
  let C := F.filter fun e=>decide (¬ Shoot a host F k e)
  have miss : (F.filter fun e=> !good e).length ≤ (A++D++C).length := by
    apply (f.sublist List.filter_sublist).length_le_of_subset
    intro e he
    obtain ⟨fe,h⟩ := List.mem_filter.mp he
    simp [A,D,C,fe]
    simp [good,Core] at h
    grind
  have smA : B*A.length ≤ s.length*(W+U) :=
    missed f s (fun e h=>(slots e h).1) (fun e h=>(slots e h).2.2.1) B U
  have smD : B*D.length ≤ s.length*(W+U) :=
    missed f s (fun e h=>(slots e h).2.1) (fun e h=>(slots e h).2.2.2.1) B U
  have smC : C.length ≤ (L.flatMap sh).length*k :=
    short f (fun e h=>(slots e h).2.2.2.2) k
  have rate (N : Nat) (h : B*N ≤ s.length*(W+U)) : 6*N ≤ F.length := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) big
  have ca := rate _ smA
  have cb := rate _ smD
  rw [List.length_append,List.length_append] at miss
  have pos : F.length ≤ 2*(F.filter good).length := by
    have := split_count F good
    omega
  have ready : s.length*n < (F.filter good).length * (U/B) := by
    have z := Nat.lt_of_lt_of_le many (Nat.mul_le_mul_right (U/B) pos)
    rw [Nat.mul_assoc 2] at z
    omega
  have ok (e) (he : e∈F.filter good) : Core a b x y host F B U k e :=
    of_decide_eq_true (List.mem_filter.mp he).2
  have inside (e) (he : e∈F.filter good) : (neighbors F a b x e U).Nodup ∧
      neighbors F a b x e U ⊆ s ∧ U/B ≤ (neighbors F a b x e U).length := by
    let H := F.filter (lane a x e U)
    have h : H.Nodup := f.sublist List.filter_sublist
    have keep (g) (hg : g ∈ H) : g∈F ∧ a g=a e := by
      obtain ⟨m,k⟩ := List.mem_filter.mp hg
      exact ⟨m,(of_decide_eq_true k).1⟩
    refine ⟨?_,?_,?_⟩
    · have inj : ∀ i∈H, ∀ j∈H, b i = b j → i = j := by
        intro i hi j hj
        exact unique i (keep i hi).1 j (keep j hj).1 ((keep i hi).2.trans (keep j hj).2.symm)
      have r (t : List M) (sub : t ⊆ H) (nd : t.Nodup) : (t.map b).Nodup := by
        induction t with
        | nil => simp
        | cons i l ih =>
          obtain ⟨u,v⟩ := List.nodup_cons.mp nd
          rw [List.map_cons,List.nodup_cons]
          refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) v⟩
          intro m
          obtain ⟨j,hj,eq⟩ := List.mem_map.mp m
          exact u (inj j (sub (List.mem_cons_of_mem _ hj)) i (sub List.mem_cons_self) eq ▸ hj)
      exact r H (List.Subset.refl _) h
    · intro i hi
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
      exact (slots g (keep g hg).1).2.1
    · rw [neighbors,List.length_map]
      have v := (ok e he).1 U (Nat.le_refl _)
      apply Nat.le_of_mul_le_mul_left _ bp
      exact Nat.le_trans (Nat.mul_div_le _ _) v
  obtain ⟨i,hi,Z,z,sz,w⟩ := popular (f.sublist List.filter_sublist) inside ready
  exact ⟨i,hi,Z,z.trans List.filter_sublist,sz,fun e h=>⟨ok e (z.subset h),w e h⟩⟩

end
end Array101.Palette
#print axioms Array101.Palette.missed
#print axioms Array101.Palette.popular
#print axioms Array101.Palette.short
#print axioms Array101.Palette.pick
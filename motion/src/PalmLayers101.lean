import AbelConcentrate101
/-! Distinct-value sparsity forces a heavy angular triple even with arbitrary
label multiplicities. Two discrete layer integrations avoid logarithmic losses. -/
namespace Array101.Abel.Palette
open Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 900000
variable {V E : Type} {s : List V} {t : List E} {w : V → Nat} {a b c : E → V}
  {μ f g : E → Nat} {L N : Nat}

def depth (s : List V) (w : V → Nat) (i : Nat) := count s (fun v => i < w v)

theorem member_le {x : V} (h : x ∈ s) (w : V → Nat) : w x ≤ total s w := by
  induction s with
  | nil => simp at h
  | cons v l ih =>
    change w x ≤ w v + total l w
    rcases List.mem_cons.mp h with rfl|hl
    · omega
    exact Nat.le_trans (ih hl) (Nat.le_add_left _ _)

theorem interval {m n : Nat} (le : m ≤ n) :
    count (List.range n) (fun i => i < m) = m := by
  change (select (List.range n) (fun i => i < m)).length = m
  apply Nat.le_antisymm
  · have f : select (List.range n) (fun i => i < m) ⊆ List.range m :=
      fun _ h => List.mem_range.mpr (select_in h).2
    simpa only [List.length_range] using!
      (List.Nodup.length_le_of_subset (List.filter_sublist.nodup List.nodup_range) f)
  · have f : List.range m ⊆ select (List.range n) (fun i => i < m) :=
      fun _ h => selected.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp h) le),
        List.mem_range.mp h⟩
    simpa only [List.length_range] using List.nodup_range.length_le_of_subset f

theorem integral (s : List V) (w : V → Nat) :
    total (List.range (total s w)) (depth s w) = total s w := by
  unfold depth
  rw [flip _ _ (fun i v => i < w v)]
  apply Nat.le_antisymm <;> refine total_mono s ?_ <;> intro v hv <;>
    exact (by rw [interval (member_le hv w)]; exact Nat.le_refl _)

theorem layers (hf : ∀ e ∈ t, f e ≤ total s w) (hg : ∀ e ∈ t, g e ≤ total s w)
    (cap : ∀ i j, L*count t (fun e => i < f e ∧ j < g e) ≤ depth s w i * depth s w j) :
    L*total t (fun e => f e*g e) ≤ total s w * total s w := by
  let u := List.range (total s w)
  have pay : total t (fun e => f e * g e) ≤
      total t (fun e => count u (fun i => i < f e) * count u (fun j => j < g e)) := by
    refine total_mono t ?_
    intro e he
    unfold u
    rw [interval (hf _ he), interval (hg _ he)]; exact Nat.le_refl _
  refine Nat.le_trans (Nat.mul_le_mul_left L pay) ?_
  rw [boxes u t (fun e i => i < f e) (fun e j => j < g e),← total_const]
  have cmp : total u (fun i => total u (fun j => depth s w i * depth s w j)) =
      total s w * total s w := by
    simp only [total_const]
    rw [show (fun i => depth s w i * total u (depth s w)) =
      fun i => total u (depth s w) * depth s w i from funext fun _ => Nat.mul_comm _ _,
      total_const]
    unfold u
    rw [integral]
  rw [← cmp]
  refine total_mono u ?_
  intro i _
  rw [← total_const]
  exact total_mono u fun j _ => cap i j

def Simple (s : List V) (t : List E) (a b : E → V) : Prop :=
  (∀ e ∈ t, a e ∈ s ∧ b e ∈ s) ∧
  ∀ e ∈ t, ∀ f ∈ t, a e = a f → b e = b f → e = f

theorem Simple.band (h : Simple s t a b) (nd : t.Nodup) (w : V → Nat) :
    total t (fun e => w (a e)*w (b e)) ≤ total s w * total s w := by
  rw [← Nat.one_mul (total t _)]
  refine layers (f:=fun e => w (a e)) (g:=fun e => w (b e))
    (fun e he => member_le (h.1 _ he).1 w) (fun e he => member_le (h.1 _ he).2 w) ?_
  intro i j
  rw [Nat.one_mul]
  let A := select s (fun v => i < w v)
  let B := select s (fun v => j < w v)
  let T := select t (fun e => i < w (a e) ∧ j < w (b e))
  change T.length ≤ A.length*B.length
  rw [← box_length]
  refine charge (f:=fun e => (a e,b e)) (List.filter_sublist.nodup nd) ?_ ?_
  · intro e he
    obtain ⟨et,fa,fb⟩ := select_in he
    exact mem_box.mpr ⟨selected.mpr ⟨(h.1 _ et).1,fa⟩,selected.mpr ⟨(h.1 _ et).2,fb⟩⟩
  intro e he f hf eq
  exact h.2 _ (select_in he).1 _ (select_in hf).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)


def base (a b c : E → V) (w : V → Nat) (i : E) :=
  min (w (a i)) (min (w (b i)) (w (c i)))

def low (s : List V) (w : V → Nat) (f : E → Nat) (N : Nat) (i : E) :=
  N ≤ count s (fun v => f i ≤ w v)

def Sparse (s : List V) (t : List E) (a b c : E → V) (L N : Nat) : Prop :=
  ∀ l : List V, l.Sublist s → N ≤ l.length →
    L*L * count t (fun e => a e ∈ l ∧ b e ∈ l ∧ c e ∈ l) ≤ l.length*l.length

theorem bottom (ab : Simple s t a b) (bc : Simple s t b c)
    (sp : Sparse s t a b c L N) (w : V → Nat) :
    L*L * total (select t (low s w (base a b c w) N))
      (fun e => base a b c w e * base a b c w e) ≤ total s w * total s w := by
  let f := base a b c w
  let T := select t (low s w f N)
  have m (e : E) (he : e ∈ T) : f e ≤ total s w := by
    exact Nat.le_trans (Nat.min_le_left _ _) (member_le (ab.1 _ (select_in he).1).1 w)
  refine layers m m ?_
  intro i j
  let u := max i j
  let l := select s (fun v => u < w v)
  let P := fun e => i < f e ∧ j < f e
  by_cases hi : N ≤ l.length
  · have h1 : count T P ≤ count t (fun e => a e ∈ l ∧ b e ∈ l ∧ c e ∈ l) := by
      rw [count_total,count_total]
      refine Nat.le_trans (total_sub (show T.Sublist t from List.filter_sublist) _) ?_
      rw [← count_total,← count_total]
      apply count_mono
      intro e he h
      have h2 : u < f e := Nat.max_lt.mpr h
      unfold f base at h2
      obtain ⟨ha,hb⟩ := ab.1 _ he
      have hc := (bc.1 _ he).2
      exact ⟨selected.mpr ⟨ha,by omega⟩,selected.mpr ⟨hb,by omega⟩,selected.mpr ⟨hc,by omega⟩⟩
    refine Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_trans (sp l List.filter_sublist hi) ?_)
    exact Nat.mul_le_mul (count_mono s fun _ _ h => Nat.lt_of_le_of_lt (Nat.le_max_left i j) h)
      (count_mono s fun _ _ h => Nat.lt_of_le_of_lt (Nat.le_max_right i j) h)
  have hn : count T P = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (show 0 < (select T P).length from h))
    obtain ⟨et,hp⟩ := select_in he
    have h2 : u < f e := Nat.max_lt.mpr hp
    exact hi (Nat.le_trans (select_in et).2
      (count_mono s fun _ _ hv => Nat.lt_of_lt_of_le h2 hv))
  change L*L*count T P ≤ _
  rw [hn,Nat.mul_zero]
  exact Nat.zero_le _

theorem least {l : List E} (ne : l ≠ []) (f : E → Nat) : ∃ e ∈ l, ∀ j ∈ l, f e ≤ f j := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : xs = []
    · exact ⟨x,List.mem_cons_self,by simp [hx]⟩
    obtain ⟨e,he,hj⟩ := ih hx
    rcases Nat.le_total (f e) (f x) with h|h
    · exact ⟨e,List.mem_cons_of_mem _ he,fun j h1 => by
        rcases List.mem_cons.mp h1 with rfl|h2
        · exact h
        exact hj j h2⟩
    exact ⟨x,List.mem_cons_self,fun j h1 => by
      rcases List.mem_cons.mp h1 with rfl|h2
      · exact Nat.le_refl _
      exact Nat.le_trans h (hj j h2)⟩

theorem top (ab : Simple s t a b) (nd : t.Nodup) (w : V → Nat) (c : E → V) (N : Nat) :
    (select t (fun e => ¬low s w (base a b c w) N e)).length ≤ N*N := by
  let f := base a b c w
  let T := select t (fun e => ¬ low s w f N e)
  by_cases hn : T = []
  · change T.length ≤ _
    rw [hn]; exact Nat.zero_le _
  obtain ⟨e,he,hle⟩ := least hn f
  let p := select s (fun v => f e ≤ w v)
  have hp : p.length ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (select_in he).2)
  refine Nat.le_trans ?_ (Nat.mul_le_mul hp hp)
  rw [← box_length]
  refine charge (f:=fun i => (a i,b i)) (List.filter_sublist.nodup nd) ?_ ?_
  · intro i hi
    have h := hle _ hi
    obtain ⟨ha,hb⟩ := ab.1 _ (select_in hi).1
    exact mem_box.mpr ⟨selected.mpr ⟨ha,Nat.le_trans h (Nat.min_le_left _ _)⟩,
      selected.mpr ⟨hb,Nat.le_trans h (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))⟩⟩
  intro i hi j hj eq
  exact ab.2 _ (select_in hi).1 _ (select_in hj).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem first {x y z k : Nat} (xy : k ≤ x*y) (zx : k ≤ z*x) (L : Nat) :
    L*k ≤ y*z + L*L*(x*x) := by
  rcases Nat.le_total (L*x) y with h|h
  · have h1 := Nat.mul_le_mul_left L zx
    have h2 := Nat.mul_le_mul_right z h
    rw [Nat.mul_comm z x,← Nat.mul_assoc] at h1
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_right _ _)
  have h1 := Nat.mul_le_mul_left L xy
  have h2 := Nat.mul_le_mul_left (L*x) h
  rw [← Nat.mul_assoc] at h1
  rw [show L*x*(L*x) = L*L*(x*x) by grind] at h2
  exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_left _ _)

theorem price {x y z m : Nat} (xy : m ≤ x*y) (yz : m ≤ y*z) (zx : m ≤ z*x) (L : Nat) :
    L*m ≤ x*y + y*z + z*x + L*L*(min x (min y z)* min x (min y z)) := by
  by_cases h : x ≤ min y z
  · rw [Nat.min_eq_left h]
    have := first xy zx L
    omega
  rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
  rcases Nat.le_total y z with hy|hz
  · rw [Nat.min_eq_left hy]
    have := first yz xy L
    omega
  rw [Nat.min_eq_right hz]
  have := first zx yz L
  omega

theorem budget (ab : Simple s t a b) (bc : Simple s t b c) (ca : Simple s t c a) (nd : t.Nodup)
    (sp : Sparse s t a b c L N)
    (pay : ∀ e ∈ t, μ e ≤ w (a e)*w (b e) ∧ μ e ≤ w (b e)*w (c e) ∧
      μ e ≤ w (c e)*w (a e)) :
    L*total (select t (low s w (base a b c w) N)) μ ≤ 4*(total s w * total s w) := by
  let T := select t (low s w (base a b c w) N)
  have sub : T.Sublist t := List.filter_sublist
  let pair := fun (p q : E → V) e => w (p e)*w (q e)
  have bound (p q : E → V) (h : Simple s t p q) :
      total T (pair p q) ≤ total s w * total s w :=
    Nat.le_trans (total_sub sub _) (h.band nd w)
  have lowcap := bottom ab bc sp w
  let f := base a b c w
  have payT : L * total T μ ≤ total T (fun e =>
      pair a b e + pair b c e + pair c a e + L*L*(f e*f e)) := by
    rw [← total_const]
    refine total_mono T ?_
    intro e he
    obtain ⟨h,k,j⟩ := pay _ (sub.subset he)
    exact price h k j L
  rw [total_plus,total_plus,total_plus,total_const T (fun e => f e*f e) (L*L)] at payT
  change L*L*total T (fun e => f e*f e) ≤ _ at lowcap
  change L*total T μ ≤ _
  have := bound a b ab
  have := bound b c bc
  have := bound c a ca
  omega

/-- With pair-determined incidence, any fixed sparse bound at every sufficiently
large distinct-value level forces a positive share of one angular triple. -/
theorem heavy {D : Nat} (ab : Simple s t a b) (bc : Simple s t b c)
    (ca : Simple s t c a) (nd : t.Nodup) (pos : 0 < total t μ)
    (sp : Sparse s t a b c (8*D) N)
    (pay : ∀ e ∈ t, μ e ≤ w (a e)*w (b e) ∧ μ e ≤ w (b e)*w (c e) ∧
      μ e ≤ w (c e)*w (a e))
    (dense : total s w * total s w ≤ D*total t μ) (hd : 0 < D) :
    ∃ e ∈ t, total t μ < 4*(N*N)*μ e := by
  let p := low s w (base a b c w) N
  let T := select t p
  let U := select t (fun e => ¬p e)
  have m := top ab nd w c N
  change U.length ≤ N*N at m
  have payT := Nat.le_trans (budget ab bc ca nd sp pay) (Nat.mul_le_mul_left 4 dense)
  change 8*D*total T μ ≤ _ at payT
  rw [show 8*D*total T μ = 4*D*(2*total T μ) by grind,← Nat.mul_assoc 4 D] at payT
  have cap := Nat.le_of_mul_le_mul_left payT (Nat.mul_pos (by decide) hd)
  apply Classical.byContradiction
  intro no
  have payU : 4*(N*N)*total U μ ≤ N*N*total t μ := by
    rw [← total_const]
    refine Nat.le_trans (total_le U _ (total t μ) ?_) (Nat.mul_le_mul_right _ m)
    exact fun e he => Nat.le_of_not_gt fun h => no ⟨e,(select_in he).1,h⟩
  have mid := sumPart t p μ
  change total T μ + total U μ = _ at mid
  by_cases hn : 0 < N*N
  · rw [show 4*(N*N)*total U μ = N*N*(4*total U μ) by grind] at payU
    have := Nat.le_of_mul_le_mul_left payU hn
    omega
  have hu : U = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hu,show total [] μ = 0 from rfl] at mid
  omega

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.heavy

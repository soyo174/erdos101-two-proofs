import ApertureCluster101
/- Uniform pair pinning: from intervals with common right label or from
same-scale stars. No archimedean powers or rank-to-distance assumption. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

variable {s : List V} {t : List E} {a b : E → V}

theorem pair_iff {i : V} {e : E} : (i,e) ∈ pairs s t ↔ i ∈ s ∧ e ∈ t := by
  simp [pairs]

theorem pair_unique (n : s.Nodup) (m : t.Nodup) : (pairs s t).Nodup := by
  unfold pairs
  refine List.pairwise_flatMap.mpr ⟨?_, List.Pairwise.imp ?_ n⟩
  · intro i _
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun _ h => by exact False.elim (by grind)) m)
  · intro i j ne l hl k hk eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hk
    exact ne (Prod.mk.inj eq).1

theorem tally (s : List V) (f : V → List E) (L n : Nat) :
    2*n*L*(s.flatMap f).length ≤
      n*n*(s.flatMap (fun i => pairs (f i) (f i))).length + L*L*s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have two (a b : Nat) : 2*a*b ≤ a*a+b*b := by
      rcases Nat.le_total a b with h|h
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        grind
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        grind
    have := two (n*(f i).length) L
    simp only [List.flatMap_cons,List.length_append,prod_len,List.length_cons]
    grind

def fiber (b : E → V) (t : List E) (i : V) := part t (fun e => b e = i)
def fan (b : E → V) (s : List V) (t : List E) :=
  s.flatMap (fun i => pairs (fiber b t i) (fiber b t i))

@[simp] theorem mem_fiber {i : V} {e : E} :
    e ∈ fiber b t i ↔ e ∈ t ∧ b e = i := mem

theorem fan_size (m : t.Nodup) (l : 0 < s.length) (h : ∀ i ∈ t, b i ∈ s) :
    t.length*t.length ≤ s.length*(fan b s t).length := by
  have sub' : t ⊆ s.flatMap (fiber b t) :=
    fun e he => List.mem_flatMap.mpr ⟨b e,h e he,mem_fiber.mpr ⟨he,rfl⟩⟩
  have x := tally s (fiber b t) t.length s.length
  have y := Nat.mul_le_mul_left (2*s.length*t.length) (m.length_le_of_subset sub')
  apply Nat.le_of_mul_le_mul_left _ l
  unfold fan
  grind

theorem fan_unique (m : t.Nodup) (n : s.Nodup) : (fan b s t).Nodup := by
  unfold fan
  refine List.pairwise_flatMap.mpr ⟨?_,List.Pairwise.imp ?_ n⟩
  · intro i _
    exact pair_unique (cell m) (cell m)
  · intro i j ne p hp q hq eq
    subst q
    cases p with
    | mk e f =>
      have a := (mem_fiber.mp (pair_iff.mp hp).1).2
      have c := (mem_fiber.mp (pair_iff.mp hq).1).2
      exact ne (a.symm.trans c)

theorem fan_data {i j : E} (h : (i,j) ∈ fan b s t) : i ∈ t ∧ j ∈ t ∧ b i = b j := by
  obtain ⟨v,_,set⟩ := List.mem_flatMap.mp h
  have l := mem_fiber.mp (pair_iff.mp set).1
  have r := mem_fiber.mp (pair_iff.mp set).2
  exact ⟨l.1,r.1,l.2.trans r.2.symm⟩

def pencils (s : List V) (t : List E) (P : V → E → Prop) :=
  s.flatMap (fun i => (part t (P i)).map (fun e => (i,e)))

theorem pencils_have {P : V → E → Prop} {i : V} {e : E} (u : i ∈ s) (v : e ∈ t) (p : P i e) :
    (i,e) ∈ pencils s t P :=
  List.mem_flatMap.mpr ⟨i,u,List.mem_map.mpr ⟨e,mem.mpr ⟨v,p⟩,rfl⟩⟩

theorem pencils_bound {P : V → E → Prop} {m : Nat}
    (cap : ∀ i ∈ s, (part t (P i)).length ≤ m) :
    (pencils s t P).length ≤ s.length*m := by
  induction s with
  | nil => simp [pencils]
  | cons i s ih =>
    have q := ih (fun j hj => cap j (by simp [hj]))
    have p := cap i (by simp)
    unfold pencils at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

structure Links (s : List V) (t : List E) (a b : E → V) : Prop where
  left : ∀ i ∈ t, a i ∈ s
  right : ∀ i ∈ t, b i ∈ s
  inj : ∀ i ∈ t, ∀ j ∈ t, a i = a j → b i = b j → i = j

theorem Links.thin (h : Links s t a b) {v : List E} (sub' : v ⊆ t) : Links s v a b :=
  ⟨fun _ e => h.left _ (sub' e),fun _ e => h.right _ (sub' e),
    fun _ i _ j => h.inj _ (sub' i) _ (sub' j)⟩

theorem Links.fan_pencils (h : Links s t a b) (sn : s.Nodup) (tn : t.Nodup)
    (P : V → E → Prop) (turn : ∀ e ∈ t, ∀ f ∈ t, b e = b f → P (a f) e ∨ P (a e) f) :
    (fan b s t).length ≤ 2*(pencils s t P).length := by
  let q := fun z : E × E => P (a z.2) z.1
  have sum := balance (fan b s t) q
  have left : (part (fan b s t) q).length ≤ (pencils s t P).length := by
    apply fit (f:=fun z : E×E => (a z.2,z.1)) (cell (fan_unique tn sn))
    · rintro ⟨e,f⟩ m
      obtain ⟨j,p⟩ := mem.mp m
      have a' := fan_data j
      exact pencils_have (h.left _ a'.2.1) a'.1 p
    · rintro ⟨i,j⟩ m ⟨u,v⟩ n eq
      obtain ⟨c,d⟩ := Prod.mk.inj eq
      obtain ⟨_,j',ij⟩ := fan_data (mem.mp m).1
      obtain ⟨_,v',uv⟩ := fan_data (mem.mp n).1
      exact Prod.ext d (h.inj j j' v v' c (ij.symm.trans ((congrArg b d).trans uv)))
  have right : (part (fan b s t) fun z => ¬q z).length ≤ (pencils s t P).length := by
    apply fit (f:=fun z : E×E => (a z.1,z.2)) (cell (fan_unique tn sn))
    · rintro ⟨e,f⟩ m
      obtain ⟨j,p⟩ := mem.mp m
      obtain ⟨he,hf,l⟩ := fan_data j
      exact pencils_have (h.left _ he) hf ((turn _ he _ hf l).resolve_left p)
    · rintro ⟨i,j⟩ m ⟨u,v⟩ n eq
      obtain ⟨c,d⟩ := Prod.mk.inj eq
      obtain ⟨i',_,ij⟩ := fan_data (mem.mp m).1
      obtain ⟨u',_,uv⟩ := fan_data (mem.mp n).1
      exact Prod.ext (h.inj i i' u u' c (ij.trans ((congrArg b d).trans uv.symm))) d
  omega

theorem peak {s : List V} (sp : 0 < s.length) (f : V → Nat) :
    ∃ i ∈ s, ∀ j ∈ s, f j ≤ f i := by
  induction s with
  | nil => simp at sp
  | cons i s ih =>
    by_cases p : 0 < s.length
    · obtain ⟨j,m,a⟩ := ih p
      rcases Nat.le_total (f i) (f j) with h|h
      · refine ⟨j, by simp [m],?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|u
        · exact h
        · exact a _ u
      · refine ⟨i, by simp,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|u
        · exact Nat.le_refl _
        · exact Nat.le_trans (a _ u) h
    · have z := List.length_eq_zero_iff.mp (by omega : s.length = 0)
      simp [z]

theorem Links.pin (h : Links s t a b) (sn : s.Nodup) (tn : t.Nodup)
    (sp : 0 < s.length) (P : V → E → Prop)
    (turn : ∀ e ∈ t, ∀ f ∈ t, b e = b f → P (a f) e ∨ P (a e) f) :
    ∃ i ∈ s, t.length*t.length ≤ 2*s.length*s.length*(part t (P i)).length := by
  obtain ⟨i,hi,mx⟩ := peak sp (fun j => (part t (P j)).length)
  have c := Nat.le_trans (h.fan_pencils sn tn P turn) (Nat.mul_le_mul_left 2 (pencils_bound mx))
  have d := Nat.le_trans (fan_size tn sp h.right) (Nat.mul_le_mul_left s.length c)
  exact ⟨i,hi,by grind⟩

/-- Integer inverse density after pinning; multiply the former inverse's square by two. -/
theorem Links.dense (h : Links s t a b) (sn : s.Nodup) (tn : t.Nodup)
    (sp : 0 < s.length) {D : Nat} (rate : s.length*s.length ≤ D*t.length) (P : V → E → Prop)
    (turn : ∀ e ∈ t, ∀ f ∈ t, b e = b f → P (a f) e ∨ P (a e) f) :
    ∃ i ∈ s, s.length*s.length ≤ 2*D*D*(part t (P i)).length := by
  obtain ⟨i,hi,p⟩ := h.pin sn tn sp P turn
  have a' := Nat.mul_le_mul rate rate
  have b' := Nat.mul_le_mul_left (D*D) p
  refine ⟨i,hi,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos sp sp)
  grind

variable {L : Type u} [LE L] [LT L] [Std.IsLinearOrder L] [Std.LawfulOrderLT L]

theorem Links.interval (h : Links s t a b) (sn : s.Nodup) (tn : t.Nodup)
    (sp : 0 < s.length) {D : Nat} (rate : s.length*s.length ≤ D*t.length)
    (l r : V → L) (ordered : ∀ e ∈ t, l (a e) ≤ r (b e)) :
    ∃ i ∈ s, s.length*s.length ≤ 2*D*D*(part t (fun e => l (a e) ≤ l i ∧ l i ≤ r (b e))).length := by
  apply h.dense sn tn sp rate (fun i e => l (a e) ≤ l i ∧ l i ≤ r (b e))
  intro e he f hf eq
  have := ordered _ he
  have := ordered _ hf
  grind

end
end Aperture101.Net

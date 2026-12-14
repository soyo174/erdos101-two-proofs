import PalmNeedles101
/-! Off-diagonal collision budget for angle triples. -/
namespace Array101.Abel.Palette
open Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 900000
variable {V E : Type} {s : List V} {t : List E} {a b c : E → V} {k n : Nat}

theorem double (t : List E) (f : E → E → Nat) :
    total t (fun i => total t (f i)) = total (box t t) (fun p => f p.1 p.2) := by
  have aux (l : List E) : total l (fun i => total t (f i)) =
      total (box l t) (fun p => f p.1 p.2) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [show box (x::l) t = t.map (fun j => (x,j)) ++ box l t from rfl]
      change total t (f x) + total l (fun i => total t (f i)) = _
      rw [ih]
      simp [total,Function.comp_def]
  exact aux t

theorem cs (l : List V) (f : V → Nat) :
    total l f * total l f ≤ l.length * total l (fun i => f i * f i) := by
  have term (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
    rcases Nat.le_total x y with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show x*x+(x+m)*(x+m) = 2*(x*(x+m)) + m*m by grind]
      omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+m)*(y+m)+y*y = 2*((y+m)*y) + m*m by grind]
    omega
  have h : total l (fun i => total l (fun j => 2*(f j*f i))) ≤
      total l (fun i => total l (fun j => f i*f i+f j*f j)) :=
    total_mono _ fun _ _ => total_mono _ fun _ _ => Nat.le_trans (term _ _) (Nat.le_of_eq (Nat.add_comm _ _))
  have t (x : Nat) : total l (fun i => f i*x) = x*total l f := by
    rw [← total_const]; exact congrArg _ (funext fun _ => Nat.mul_comm _ _)
  simp only [total_plus,total_const,t] at h
  simp only [total_flat] at h
  rw [show (fun a => f a * (l.length * f a)) = fun a => l.length * (f a * f a) from
    funext fun _ => by grind, total_const] at h
  omega

theorem singleton {l : List E} (nd : l.Nodup) {p : E → Prop} {i : E}
    (imp : ∀ j, p j → j=i) : count l p ≤ 1 :=
  (show (select l p).Nodup from List.filter_sublist.nodup nd).length_le_of_subset
    (l₂:=[i]) (fun _ hj => List.mem_singleton.mpr (imp _ (select_in hj).2))

def cross (t : List E) (c : E → V) :=
  select (box t t) (fun p => c p.1 = c p.2 ∧ p.1 ≠ p.2)

theorem collision (nd : t.Nodup) (ground : ∀ i ∈ t, c i ∈ s) :
    t.length*t.length ≤ s.length * (t.length + (cross t c).length) := by
  let w := vals t c
  have sub : w ⊆ s := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := val_in.mp hv
    exact ground _ hi
  have z := cs w (frequency t c)
  rw [size t c] at z
  refine Nat.le_trans z (Nat.mul_le_mul ((clean _).length_le_of_subset sub) ?_)
  unfold frequency
  rw [boxes t w (fun v i => c i = v) (fun v i => c i = v)]
  have h (i j : E) :
      count w (fun v => c i = v ∧ c j = v) ≤ yes (j=i) + yes (c i = c j ∧ i ≠ j) := by
    by_cases h : c i = c j
    · have u : count w (fun v => c i = v ∧ c j = v) ≤ 1 :=
        singleton (i:=c i) (clean _) (fun _ e => e.1.symm)
      unfold yes
      split <;> split <;> grind
    have eq : select w (fun v => c i = v ∧ c j = v) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have := (select_in hv).2
      grind
    change (select w (fun v => c i = v ∧ c j = v)).length ≤ _
    rw [eq]; exact Nat.zero_le _
  have H (i : E) : total t (fun j => count w (fun v => c i = v ∧ c j = v)) ≤
      total t (fun j => yes (j=i) + yes (c i = c j ∧ i ≠ j)) :=
    total_mono t fun j _ => h i j
  refine Nat.le_trans (total_mono t fun i _ => H i) ?_
  simp only [total_plus]
  rw [double t (fun i j => yes (c i = c j ∧ i ≠ j)), ← count_total]
  refine Nat.add_le_add ?_ (Nat.le_refl _)
  rw [← Nat.mul_one t.length] 
  exact total_le _ _ _ fun i _ => by rw [← count_total]; exact singleton (i:=i) nd (fun _ h => h)

def curve (a : E → V) (p : E×E) := (a p.1,a p.2)

def chargeAt (L : Nat) := 5*((L*L)*(L*L))
def threshold (L : Nat) := chargeAt L * chargeAt L * chargeAt L

theorem restrict (ab : Simple s t a b) (nd : t.Nodup) (ground : ∀ i ∈ t, c i ∈ s)
    {x y : E×E → Nat}
    (ordered : Graphs (cross t c) (box s s) (curve a) x y s.length)
    {L : Nat} (pl : 0 < L) (wide : threshold L ≤ s.length) :
    L*L*t.length ≤ s.length * s.length := by
  let n := s.length
  let k := chargeAt L
  have kp : 0 < k := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos pl pl) (Nat.mul_pos pl pl))
  have kn : k ≤ n := by
    have a := Nat.mul_le_mul_right k (show 1 ≤ k from kp)
    rw [Nat.one_mul] at a
    have b := Nat.mul_le_mul_right k a
    change k*k*k ≤ n at wide
    omega
  have card : t.length ≤ n*n := by
    change t.length ≤ s.length * s.length
    rw [← box_length]
    exact charge (f:=fun e => (a e,b e)) nd (fun e he => mem_box.mpr (ab.1 _ he))
      (fun i hi j hj eq => ab.2 _ hi _ hj (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  have first := Nat.mul_le_mul kn card
  rw [show n*(n*n) = n*n*n by grind] at first
  have off : k*(cross t c).length ≤ 4*(n*n*n) := incidence
    (List.filter_sublist.nodup (cleanBox nd nd)) ordered kp (by rw [box_length]; exact Nat.le_refl _) wide
  have upper : k*t.length+k*(cross t c).length ≤ 5*(n*n*n) := by omega
  have all := Nat.mul_le_mul_left k (collision nd ground)
  change k * (t.length*t.length) ≤ k * (n * (t.length + (cross t c).length)) at all
  rw [Nat.mul_left_comm k n, Nat.mul_add k] at all
  have paid := Nat.le_trans all (Nat.mul_le_mul_left n upper)
  unfold k chargeAt at paid
  rw [show 5*(L*L*(L*L))*(t.length*t.length) = 5*((L*L*t.length)*(L*L*t.length)) by grind,
      show n*(5*(n*n*n)) = 5*((n*n)*(n*n)) by grind] at paid
  have shed := Nat.le_of_mul_le_mul_left paid (by decide)
  apply Nat.le_of_not_gt
  intro gt
  exact Nat.not_lt_of_le shed (Nat.mul_lt_mul_of_lt_of_lt gt gt)

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.restrict

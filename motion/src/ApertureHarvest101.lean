import AperturePinned101
/- Deterministic two-stage sampling, with explicit constants. -/
namespace Aperture101.Harvest
open Classical CapAD101 Net
noncomputable section
set_option maxHeartbeats 950000
variable {A V : Type}


theorem mtick (s : List A) (P : A → Prop) :
    mass s (fun i => tick (P i)) = (part s P).length := by
  induction s with
  | nil => rfl
  | cons i s h =>
    rw [mass_cons,h]; unfold part tick
    by_cases a : P i <;> simp [a, Nat.add_comm]

theorem msum (s : List A) (f g : A → Nat) :
    mass s (fun i => f i + g i) = mass s f + mass s g := by
  induction s with
  | nil => rfl
  | cons i s h => simp only [mass_cons,h]; omega

theorem flip (s : List A) (t : List V) (f : A → V → Nat) :
    mass s (fun i => mass t (f i)) =
      mass t (fun j => mass s (fun i => f i j)) := by
  induction s with
  | nil => simp only [mass_nil,mass_const,Nat.mul_zero]
  | cons i s h =>
    simp only [mass_cons,h]
    exact (msum t _ _).symm

theorem plift {s : List A} (p q : A → Prop) (nd : s.Nodup)
    (f : ∀ i ∈ s, p i → q i) :
    (part s p).length ≤ (part s q).length :=
  (cell nd).length_le_of_subset fun i m =>
    mem.mpr ⟨(mem.mp m).1,f i (mem.mp m).1 (mem.mp m).2⟩

theorem pspill (s : List V) (p q : V → Prop) :
    (part s p).length ≤ (part s (fun i => p i ∧ ¬ q i)).length +
    (part s (fun i => p i ∧ q i)).length := by
  rw [←mtick,←mtick,←mtick,←msum]
  refine mass_mono ?_
  intro i _
  unfold tick
  split <;> split <;> split <;> grind

theorem available {t l : List V} {p : V → Prop} {d c : Nat}
    (nd : t.Nodup) (many : d+c ≤ (part t p).length) (few : (part l p).length<c) :
    d ≤ (part t (fun j => p j ∧ j ∉ l)).length := by
  have q := pspill t p (fun j => j∈l)
  have r : (part t (fun j => p j ∧ j ∈ l)).length ≤ (part l p).length :=
    (cell nd).length_le_of_subset fun _ h => mem.mpr ⟨(mem.mp h).2.2,(mem.mp h).2.1⟩
  omega

variable {s : List A} {t l : List V} {R : A → V → Prop} {d c r u : Nat}

def low (R : A → V → Prop) (c : Nat) (l : List V) (i : A) : Prop :=
  (part l (R i)).length < c

def covered (s : List A) (R : A → V → Prop) (c : Nat) (l : List V) :=
  mass s (fun i => min (part l (R i)).length c)

theorem improve (nd : t.Nodup) (many : ∀ i∈s, d+c ≤ (part t (R i)).length)
    (dp : 0 < d) (rp : 0 < r) (p : 0 < t.length)
    (fail : r ≤ (part s (low R c l)).length) :
    ∃ j∈t, j ∉ l ∧ t.length * covered s R c l + r*d ≤
      t.length * covered s R c (j::l) := by
  let bad := part s (low R c l)
  let f := fun i j => tick (R i j ∧ j ∉ l)
  have size : r*d ≤ mass bad (fun i => mass t (f i)) := by
    have g : r*d ≤ mass bad (fun _ => d) :=
      by rw [mass_const]; exact Nat.mul_le_mul_right _ fail
    refine Nat.le_trans g (mass_mono ?_)
    intro i h
    unfold f
    rw [mtick]
    exact available nd (many i (mem.mp h).1) (mem.mp h).2
  obtain ⟨j,hj,peak'⟩ := peak p (fun k => mass bad (fun i => f i k))
  rw [flip] at size
  have q := Nat.le_trans size (mass_mono peak')
  rw [mass_const] at q
  have jl : j∉l := by
    intro jl
    have z := Nat.mul_pos rp dp
    simp [f,tick,jl,mass_const] at q
    omega
  have rise : covered s R c l + mass bad (fun i => f i j) ≤ covered s R c (j::l) := by
    clear q size peak' fail many
    unfold covered bad
    induction s with
    | nil => exact Nat.le_refl _
    | cons i s h =>
      simp only [mass_cons]
      by_cases w : low R c l i
      · rw [show part (i::s) (low R c l) = i :: part s (low R c l) by simp [part,w],mass_cons]
        unfold low at w
        by_cases j' : R i j
        · rw [show part (j::l) (R i) = j :: part l (R i) by simp [part,j'],List.length_cons]
          rw [show f i j=1 by simp [f,tick,jl,j']]
          omega
        · rw [show part (j::l) (R i) = part l (R i) by simp [part,j']]
          rw [show f i j=0 by simp [f,tick,j']]
          omega
      · rw [show part (i::s) (low R c l)=part s (low R c l) by simp [part,w]]
        have hle : (part l (R i)).length ≤ (part (j::l) (R i)).length := by
          by_cases e : R i j <;> simp [part,e]
        omega
  have up := Nat.mul_le_mul_left t.length rise
  rw [Nat.mul_add] at up
  exact ⟨j,hj,jl, by omega⟩

theorem run (nd : t.Nodup) (many : ∀ i∈s, d+c ≤ (part t (R i)).length)
    (dp : 0 < d) (rp : 0 < r) (p : 0 < t.length)
    (sub : l ⊆ t) (nn : l.Nodup)
    (goal : t.length * (s.length * c) < t.length * covered s R c l + u*(r*d)) :
    ∃ k:List V, k ⊆ t ∧ k.Nodup ∧ k.length≤l.length+u ∧
      (part s (low R c k)).length < r := by
  induction u generalizing l with
  | zero =>
    have cap : covered s R c l ≤ s.length*c :=
      Nat.le_trans (mass_mono (s:=s) (f:=fun i => min (part l (R i)).length c) (g:=fun _ => c)
        (fun _ _ => Nat.min_le_right _ _)) (Nat.le_of_eq (mass_const _ _))
    rw [Nat.zero_mul,Nat.add_zero] at goal
    exact (Nat.not_lt_of_le (Nat.mul_le_mul_left _ cap) goal).elim
  | succ u ih =>
    by_cases fail : r ≤ (part s (low R c l)).length
    · obtain ⟨j,hj,jl,up⟩ := improve nd many dp rp p fail
      have goal' : t.length * (s.length * c) <
          t.length * covered s R c (j::l)+u*(r*d) := by
        rw [Nat.succ_mul] at goal;omega
      obtain ⟨k,h,v,a,z⟩ := ih (l:=j::l) (List.cons_subset.mpr ⟨hj,sub⟩)
        (List.nodup_cons.mpr ⟨jl,nn⟩) goal'
      rw [List.length_cons] at a
      exact ⟨k,h,v,by omega,z⟩
    · exact ⟨l,sub,nn,by omega,by omega⟩

/-- Cap each row at c and fill all but fewer than r rows. -/
theorem choose (nd : t.Nodup) (many : ∀ i∈s, d+c ≤ (part t (R i)).length)
    (dp : 0 < d) (rp : 0 < r) (p : 0 < t.length)
    (goal : t.length * (s.length * c) < u*(r*d)) :
    ∃ k:List V, k ⊆ t ∧ k.Nodup ∧ k.length≤u ∧
      (part s (low R c k)).length < r := by
  simpa using run (l:=[]) nd many dp rp p (by simp) (by simp)
    (u:=u) (Nat.lt_of_lt_of_le goal (Nat.le_add_left _ _))

theorem integer {n L : Nat} (dp : 0 < d) (dn : n ≤ L*d)
    (big : 2*L ≤ n.sqrt) (p : 0<L) :
    n.sqrt+2≤d ∧
    n*(n*(n.sqrt+2)) < (L*L*(n.sqrt+2)+1)*(d*d) ∧
    n*(n*2) < (2*L*(n.sqrt+3)+1)*(d*n.sqrt) := by
  have z := Nat.sqrt_le n
  have h := Nat.lt_succ_sqrt n
  have pos : 0<n.sqrt := by omega
  have step := Nat.mul_le_mul_right n.sqrt big
  have lo : L*(n.sqrt+2) ≤ L*d := by
    rw [Nat.mul_add]
    have w : 2*L ≤ L*n.sqrt := by
      have o := Nat.mul_le_mul_left L (show 2 ≤ n.sqrt by omega)
      rw [Nat.mul_comm L 2] at o;exact o
    grind
  refine ⟨Nat.le_of_mul_le_mul_left lo p,?_,?_⟩
  · have q := Nat.mul_le_mul_right (n.sqrt+2) (Nat.mul_le_mul dn dn)
    have m := Nat.mul_pos dp dp
    grind
  · have v : n ≤ n.sqrt*(n.sqrt+3) := by grind
    have q := Nat.mul_le_mul_right 2 (Nat.mul_le_mul dn v)
    have m := Nat.mul_pos dp pos
    grind

/-- A star row assigns two possible predecessor labels per marked line,
injective in each slot on that row. -/
structure Grid (s : List V) (u : V → List A) (a b : V → A → V) : Prop where
  vertex : s.Nodup
  row : ∀ i∈s, (u i).Nodup
  in_a : ∀ i∈s, ∀ e∈u i, a i e∈s
  in_b : ∀ i∈s, ∀ e∈u i, b i e∈s
  inj_a : ∀ i∈s, ∀ e∈u i, ∀ f∈u i, a i e=a i f → e=f
  inj_b : ∀ i∈s, ∀ e∈u i, ∀ f∈u i, b i e=b i f → e=f

def both (u : V → List A) (a b : V → A → V) (k : List V) (i : V) :=
  part (u i) (fun e => a i e∈k ∧ b i e∈k)

def bill (L n : Nat) :=
  (L*L*(n.sqrt+2)+1)+(2*L*(n.sqrt+3)+1)

variable {v : List V} {u' : V → List A} {a b : V → A → V}

theorem Grid.pick (g : Grid t u' a b) {n L : Nat} (nd : t.length≤n)
    (p : 0<t.length) (dp : 0 < d) (dn : n ≤ L*d)
    (big : 2*L ≤ n.sqrt) (lp : 0<L) (deg : ∀ i∈t, 2*d≤(u' i).length) :
    ∃ k : List V, k ⊆ t ∧ k.length ≤ bill L n ∧
    ∃ v ⊆ t, (part t (fun j => j∉v)).length + 2 ≤ 2*d ∧
      ∀ i∈v, 2 ≤ (both u' a b k i).length := by
  obtain ⟨comp,first,second⟩ := integer dp dn big lp
  let X := fun i j => ∃ e ∈ u' i, a i e = j
  have many (i) (hi : i∈t) : d+(n.sqrt+2) ≤ (part t (X i)).length :=
    Nat.le_trans (Nat.le_trans (by omega : d+(n.sqrt+2)≤2*d) (deg i hi))
      (fit (f:=a i) (g.row i hi)
        (fun e he => mem.mpr ⟨g.in_a i hi e he,e,he,rfl⟩) (g.inj_a i hi))
  obtain ⟨f,ft,fnn,fc,fi⟩ := choose g.vertex many dp dp p
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul nd (Nat.mul_le_mul_right _ nd)) first)
  let y := part t (fun i => ¬low X (n.sqrt+2) f i)
  let Y := fun i j => ∃ e ∈ u' i, a i e∈f ∧ b i e = j
  have yn (i) (hi : i∈y) : n.sqrt+2 ≤ (part t (Y i)).length := by
    have hv := (mem.mp hi).1
    let rows := part (u' i) (fun e => a i e∈f)
    have cap : n.sqrt+2 ≤ (part f (X i)).length := Nat.le_of_not_lt (mem.mp hi).2
    have sub' : part f (X i) ⊆ rows.map (a i) := by
      intro j hj
      obtain ⟨hj',e,m,rfl⟩ := mem.mp hj
      exact List.mem_map.mpr ⟨e,mem.mpr ⟨m,hj'⟩,rfl⟩
    have bound := (cell fnn).length_le_of_subset sub'
    rw [List.length_map] at bound
    refine Nat.le_trans (Nat.le_trans cap bound) (fit (f:=b i) (cell (g.row i hv)) ?_ ?_)
    · intro e he
      obtain ⟨q,w⟩ := mem.mp he
      exact mem.mpr ⟨g.in_b i hv e q,e,q,w,rfl⟩
    · exact fun e he z hz => g.inj_b i hv e (mem.mp he).1 z (mem.mp hz).1
  have nd' : y.length ≤ n := Nat.le_trans (List.length_filter_le _ t) nd
  obtain ⟨w,wt,wnn,wc,wi⟩ := choose g.vertex yn (by omega) dp p
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul nd (Nat.mul_le_mul_right _ nd')) second)
  let z := part y (fun i => ¬low Y 2 w i)
  have zt : z ⊆ t := fun _ h => (mem.mp (mem.mp h).1).1
  refine ⟨f++w,List.append_subset.mpr ⟨ft,wt⟩,?_,z,zt,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add fc wc
  · have fsum := balance t (low X (n.sqrt+2) f)
    have wsum := balance y (low Y 2 w)
    have zsum := balance t (fun i => i∈z)
    have zz : z.length ≤ (part t (fun i => i∈z)).length :=
      (cell (cell g.vertex)).length_le_of_subset fun _ h => mem.mpr ⟨zt h,h⟩
    unfold z at *
    unfold y at *
    omega
  · intro i hi
    have cap : 2 ≤ (part w (Y i)).length := Nat.le_of_not_lt (mem.mp hi).2
    have sub' : part w (Y i) ⊆ (both u' a b (f++w) i).map (b i) := by
      intro j hj
      obtain ⟨h',e,m,l',rfl⟩ := mem.mp hj
      exact List.mem_map.mpr ⟨e,mem.mpr ⟨m,List.mem_append.mpr (.inl l'),
        List.mem_append.mpr (.inr h')⟩,rfl⟩
    have bound := (cell wnn).length_le_of_subset sub'
    rw [List.length_map] at bound
    exact Nat.le_trans cap bound

theorem Grid.spread (g : Grid t u' a b)
    (cross : ∀i∈t, ∀e∈u' i, ∀f∈u' i, a i e=b i f → e=f)
    (deg : ∀ i∈t, 2*d≤(u' i).length)
    (good : (part t (fun j => j∉v)).length + 2 ≤ 2*d) :
    ∀ i∈t, 2 ≤ (both u' a b v i).length := by
  intro i hi
  let P := fun e => a i e∈v ∧ b i e∈v
  let missed := part (u' i) (fun e => ¬P e)
  let out := fun e => if a i e∈v then b i e else a i e
  have cap : missed.length ≤ (part t (fun j => j∉v)).length := by
    refine fit (f:=out) (cell (g.row i hi)) ?_ ?_
    · intro e he
      obtain ⟨p,q⟩ := mem.mp he
      refine mem.mpr ?_
      unfold P at q
      unfold out
      split
      · exact ⟨g.in_b i hi e p,fun u => q ⟨by assumption,u⟩⟩
      · exact ⟨g.in_a i hi e p,by assumption⟩
    · intro e he f hf eq
      have pe := (mem.mp he).1
      have pf := (mem.mp hf).1
      unfold out at eq
      split at eq <;> split at eq
      · exact g.inj_b i hi e pe f pf eq
      · exact (cross i hi f pf e pe eq.symm).symm
      · exact cross i hi e pe f pf eq
      · exact g.inj_a i hi e pe f pf eq
  have d0 := deg i hi
  have cnt := balance (u' i) P
  change 2 ≤ (part (u' i) P).length
  unfold missed at cap
  omega

theorem Grid.depth_two (g : Grid t u' a b) {n L : Nat} (nd : t.length≤n)
    (p : 0<t.length) (dp : 0 < d) (dn : n ≤ L*d)
    (big : 2*L ≤ n.sqrt) (lp : 0<L) (deg : ∀ i∈t, 2*d≤(u' i).length)
    (cross : ∀i∈t, ∀e∈u' i, ∀f∈u' i, a i e=b i f → e=f) :
    ∃ k : List V, k ⊆ t ∧ k.length ≤ bill L n ∧ ∃ v ⊆ t,
      (∀ i∈v, 2 ≤ (both u' a b k i).length) ∧ (∀ i∈t, 2 ≤ (both u' a b v i).length) := by
  obtain ⟨k,ks,small,v,vs,good,one⟩ := g.pick nd p dp dn big lp deg
  exact ⟨k,ks,small,v,vs,one,g.spread cross deg good⟩

end
end Aperture101.Harvest

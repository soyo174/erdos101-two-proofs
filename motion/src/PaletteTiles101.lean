import PaletteHarvest101
/- Four shifted dyadic grids. All rank stamps are natural numbers: shift
the common origin and take the integer floor of each rank coordinate. -/
namespace Array101.Palette.Scale.Tile
open Classical
noncomputable section
variable {V M T : Type} {s : List V} {R : List M}
  {a b : M → V} {x y : M → Nat} {host : M → T}
  {X : Book V M T} {w : M → Nat × Nat} {f : V × V → Nat × Nat}
  {C D l J j k t i p q m n : Nat}

def Close (r x y : Nat) := x ≤ y+r ∧ y ≤ x+r

def Near (r : Nat) (x y : Nat × Nat) := Close r x.1 y.1 ∧ Close r x.2 y.2

theorem Near.self (i) (z : Nat × Nat) : Near i z z :=
  ⟨⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

theorem Near.chain {x y z : Nat × Nat} (h : Near i x y) (g : Near k y z) :
    Near (i+k) x z := by
  unfold Near Close at *
  omega

def shift (b : Bool) (j d : Nat) : Nat :=
  if b then if j%2=0 then 8*d else 4*d else 0

def slot (b : Bool) (j d x : Nat) := (x+shift b j d)/(12*d)

theorem step (b : Bool) (r : 0<t) (e : slot b j t p = slot b j t q) :
    slot b (j+1) (2*t) p = slot b (j+1) (2*t) q := by
  have d : 12*(2*t) = 12*t*2 := by ac_rfl
  unfold slot at *
  rw [d, ← Nat.div_div_eq_div_mul _ (12*t), ← Nat.div_div_eq_div_mul _ (12*t)]
  have h : shift b (j+1) (2*t) = shift b j t ∨
      shift b (j+1) (2*t) = shift b j t + 12*t := by
    unfold shift
    cases b
    · simp
    simp only [if_true]
    split <;> split <;> omega
  rcases h with k|k
  · rw [k,e]
  · have t₀ : 0<12*t := by omega
    rw [k,← Nat.add_assoc,← Nat.add_assoc,Nat.add_div_right _ t₀,
      Nat.add_div_right _ t₀,e]

theorem wide_enough (b : Bool) (r : 0<t) (e : slot b j t p = slot b j t q) :
    Close (12*t) p q := by
  have ta : 0<12*t := by omega
  have pl := Nat.div_mul_le_self (p+shift b j t) (12*t)
  have ph := Nat.lt_div_mul_add (a:=p+shift b j t) ta
  have ql := Nat.div_mul_le_self (q+shift b j t) (12*t)
  have qh := Nat.lt_div_mul_add (a:=q+shift b j t) ta
  unfold slot at e
  rw [e] at ph pl
  unfold Close
  omega

theorem rim (r : 0<t) (j p : Nat) : ∃ b:Bool, ∀q:Nat, Close t p q →
    slot b j t q = slot b j t p := by
  let u := p/(12*t)
  have l : u*(12*t) ≤ p := Nat.div_mul_le_self _ _
  have h : p < u*(12*t)+12*t := Nat.lt_div_mul_add (by omega)
  have tile (b : Bool) (k : Nat) (lo : k*(12*t) + t ≤ p+shift b j t)
      (hi : p+shift b j t + t < k*(12*t) + 12*t) :
      ∀q, Close t p q → slot b j t q = slot b j t p := by
    intro q h
    unfold Close at h
    unfold slot
    suffices pos : ∀x, Close t p x → (x+shift b j t)/(12*t) = k from
      (pos q h).trans (pos p ⟨by omega,by omega⟩).symm
    intro x m
    unfold Close at m
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.add_mul,Nat.one_mul];omega
  have b : 4*t ≤ shift true j t ∧ shift true j t ≤ 8*t := by
    simp only [shift,if_true]
    split <;> omega
  by_cases z : p < u*(12*t) + t
  · exact ⟨true,tile true u (by omega) (by omega)⟩
  by_cases q : u*(12*t) + 12*t ≤ p+t
  · exact ⟨true,tile true (u+1) (by rw [Nat.add_mul,Nat.one_mul];omega)
      (by rw [Nat.add_mul,Nat.one_mul];omega)⟩
  · exact ⟨false,tile false u (by simp [shift];omega) (by simp [shift];omega)⟩

abbrev Point := Nat × Nat
abbrev Axis := Bool × Bool

def side (t j : Nat) := t*2^j

def box (a : Axis) (t j : Nat) (z : Point) : Point :=
  (slot a.1 j (side t j) z.1,slot a.2 j (side t j) z.2)

theorem side_pos (r : 0<t) (j : Nat) : 0<side t j :=
  Nat.mul_pos r (Nat.pow_pos (by decide))

theorem nest (a : Axis) (r : 0<t) {h k : Point} (ij : i ≤ j)
    (e : box a t i h = box a t i k) : box a t j h = box a t j k := by
  induction ij with
  | refl => exact e
  | @step j _ ih =>
    have s : side t (j+1) = 2*side t j := by unfold side;rw [Nat.pow_succ];ac_rfl
    unfold box at *
    rw [s]
    exact Prod.ext (step a.1 (side_pos r j) (congrArg Prod.fst ih))
      (step a.2 (side_pos r j) (congrArg Prod.snd ih))

def tile (a : Axis) (t J j : Nat) (z : Point) : Point :=
  if j=0 then (0,0) else box a t (J-j) z

def grid (w : M→Point) (f : V×V→Point) (labels : M→List V) (r : 0<t)
    (J : Nat) (a : Axis) : RankGrid V M Point where
  labels := labels
  rowCell j e := tile a t J j (w e)
  crossCell j p := tile a t J j (f p)
  coarser := by
    intro j k e p jk h
    by_cases z : j=0
    · simp [tile,z]
    simp only [tile, if_neg z, if_neg (by omega : k ≠ 0)] at h ⊢
    exact nest a r (by omega) h

def fleet (w : M→Point) (f : V×V→Point) (labels : M→List V) (r : 0<t)
    (J : Nat) := [(false,false),(false,true),(true,false),(true,true)].map (grid w f labels r J)

theorem pack (w : M→Point) (f : V×V→Point) (labels : M→List V) (r : 0<t)
    (J : Nat) (j : Nat) (hj : j < J) (z : Point) :
    ∃G∈fleet w f labels r J, ∃d : Point, G.labels = labels ∧
      (∀e, Near (side t j) z (w e) → G.rowCell (J-j) e = d) ∧
      (∀p, Near (side t j) z (f p) → G.crossCell (J-j) p = d) ∧
      ∀e, G.rowCell (J-j) e = d → Near (12 * side t j) z (w e) := by
  obtain ⟨a,ha⟩ := rim (side_pos r j) j z.1
  obtain ⟨b,hb⟩ := rim (side_pos r j) j z.2
  have eq (y : Point) : tile (a,b) t J (J-j) y = box (a,b) t j y := by
    simp only [tile,if_neg (by omega : J-j≠0),show J-(J-j)=j by omega]
  have ok (y : Point) (h : Near (side t j) z y) :
      tile (a,b) t J (J-j) y = box (a,b) t j z := by
    rw [eq]
    exact Prod.ext (ha _ h.1) (hb _ h.2)
  refine ⟨grid w f labels r J (a,b),List.mem_map.mpr
    ⟨(a,b),by cases a <;> cases b <;> simp,rfl⟩,box (a,b) t j z,rfl,
      fun e=>ok (w e),fun p=>ok (f p),?_⟩
  intro e he
  have p := he.symm.trans (eq (w e))
  exact ⟨wide_enough a (side_pos r j) (congrArg Prod.fst p),
    wide_enough b (side_pos r j) (congrArg Prod.snd p)⟩

end
end Array101.Palette.Scale.Tile
#print axioms Array101.Palette.Scale.Tile.rim
#print axioms Array101.Palette.Scale.Tile.pack
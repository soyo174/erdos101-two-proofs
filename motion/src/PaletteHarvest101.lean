import PaletteGrove101
namespace Array101.Palette
open Classical
noncomputable section
variable {V M T I : Type} {F R : List M} {a b : M → V} {o x y : M → Nat}
  {J B H W k n : Nat} {X : Book V M T} {s : List V}
  {host : M → T} {u q : Nat → Nat} {L : List T} {g : List (RankGrid V M I)}

theorem Plan.trees (p : Plan X R s L g a b x y host H B J k W n u q) :
    ∃Z : List M, Z.Sublist R ∧ n < Z.length ∧
      ∃Y : Tree X {e // e∈Z}, ∀e, Y.host e = host e.val := by
  obtain ⟨F,h,inv,cert⟩ := RankGrid.forest g H J R (RankGrid.pairs s s)
  rw [RankGrid.size_pairs] at inv
  have ok : R.length ≤ 2*F.length := by
    apply Nat.le_of_mul_le_mul_left _ p.hp
    rw [Nat.mul_left_comm]
    have := p.budget
    omega
  have big : 6 * (s.length * (W+u J)) ≤ B*F.length := by
    have y := Nat.le_trans p.big (Nat.mul_le_mul_left B ok)
    rw [Nat.mul_left_comm B] at y
    omega
  have many : 2 * (s.length * n) < F.length * (u J/B) := by
    have y := Nat.lt_of_lt_of_le p.many (Nat.mul_le_mul_right (u J/B) ok)
    rw [Nat.mul_assoc 2] at y
    omega
  obtain ⟨v,_,Z,z,sz,w⟩ := pick (a:=a) (b:=b) (x:=x) (y:=y) (host:=host)
    (L:=L) (sh:=X.sh) (s:=s) (k:=k) (p.clean.sublist h)
    (fun e m => let u := p.slots e (h.subset m)
                ⟨u.1,u.2.1,u.2.2.2.2.1,u.2.2.2.2.2.1,u.2.2.2.2.2.2.1,u.2.2.2.2.2.2.2.1⟩)
    (fun e m f l => p.unique e (h.subset m) f (h.subset l)) p.bp big
    (by have := p.seeds; omega) many
  obtain ⟨Y,r⟩ := p.grow h cert Z (v:=v) (fun e m=>⟨z.subset m,w e m⟩)
  exact ⟨Z,z.trans h,sz,Y,r⟩

namespace Scale
def stars (C : Nat) := 12*C*(C+4)
def price (C : Nat) := 2*(C*C)
def bank (C : Nat) := 24*C*C
def wide (C : Nat) := C * bank C
def volume (C : Nat) := 2*C*price C*C
def zeta (C : Nat) := volume C*(wide C*wide C) + wide C + 1
def rate (C : Nat) := stars C*C*4+1
def level (l j : Nat) := l*2^j
def width (C l j : Nat) := wide C*level l j

variable {C l j d N : Nat}

theorem tower (c : 6 ≤ C) : 3*stars C ≤ wide C := by
  unfold wide bank stars
  have k : 3 * (12 * (C+4)) ≤ 24*C*C := by
    rw [Nat.mul_assoc 24]
    have p := Nat.mul_le_mul_right C c
    omega
  rw [show 3 * (12*C*(C+4)) = C * (3*(12*(C+4))) by ac_rfl]
  exact Nat.mul_le_mul_left _ k

theorem pos (c : 6 ≤ C) : 0<stars C :=
  Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

theorem level_pos (p : 0<l) (j : Nat) : 0<level l j :=
  Nat.mul_pos p (Nat.pow_pos (by decide))

theorem quota (c : 6 ≤ C) (l j : Nat) : 3*level l j ≤ width C l j/stars C := by
  apply (Nat.le_div_iff_mul_le (pos c)).mpr
  rw [show 3 * level l j * stars C = 3 * stars C * level l j by ac_rfl]
  exact Nat.mul_le_mul_right _ (tower c)

theorem tall (c : 6 ≤ C) (p : 0<l) (N : Nat) (h : width C l 0 ≤ 2*N) :
    ∃J, 2*N ≤ width C l J ∧ width C l J ≤ 4*N := by
  have step (i : Nat) : width C l (i+1) = 2*width C l i := by
    unfold width level
    rw [Nat.pow_succ]; ac_rfl
  have lt (i : Nat) : i < width C l i := by
    induction i with
    | zero =>
      exact Nat.mul_pos (by have := pos c; have := tower c; omega) (level_pos p _)
    | succ j h => rw [step]; omega
  have find (i : Nat) (a : 2*N ≤ width C l i) :
      ∃J, 2*N ≤ width C l J ∧ width C l J ≤ 4*N := by
    induction i with
    | zero => exact ⟨0,a,by omega⟩
    | succ j ih =>
      by_cases r : 2*N ≤ width C l j
      · exact ih r
      rw [step] at a
      exact ⟨j+1,by rw [step];omega,by rw [step];omega⟩
  exact find (2*N) (Nat.le_of_lt (lt _))

theorem spare (c : 6 ≤ C) (p : 0<l) (h : d ≤ C) (r : N ≤ C*(width C l j * width C l j)) :
    2 * d * price C * N < zeta C * (level l j * (width C l j / stars C)) := by
  have le := Nat.mul_le_mul (Nat.mul_le_mul_right (price C) (Nat.mul_le_mul_left 2 h)) r
  have step : 2*C*price C*(C*(width C l j * width C l j)) =
      volume C*(wide C*wide C)*(level l j*level l j) := by
    unfold volume width
    ac_rfl
  rw [step] at le
  have t := level_pos p j
  have q := quota c l j
  exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (show volume C*(wide C*wide C)<zeta C by unfold zeta;omega)
      (Nat.mul_pos t t))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))

theorem seed_cost (c : 6 ≤ C) (d : X.D ≤ C)
    (min : ∀ t∈L,24*C*l ≤ (X.sh t).length) :
    12*((L.flatMap X.sh).length * (2*l)) ≤ (L.flatMap X.rows).length := by
  have fee : 24*l*(L.flatMap X.sh).length ≤ 1*(L.flatMap X.rows).length := by
    rw [Nat.one_mul]
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,Nat.mul_add]
      refine Nat.add_le_add ?_ (ih (fun j h=>min j (List.mem_cons_of_mem _ h)))
      have ht : t∈t::L := List.mem_cons_self
      apply Nat.le_of_mul_le_mul_left _ (show 0<C by omega)
      rw [← Nat.mul_assoc,show C*(24*l) = 24*C*l by ac_rfl]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (min _ ht))
        (Nat.le_trans (X.density t) (Nat.mul_le_mul_right _ d))
  rw [Nat.one_mul] at fee
  rw [show 12*((L.flatMap X.sh).length * (2*l)) =
      24*l*(L.flatMap X.sh).length by rw [show 24=12*2 by decide];ac_rfl]
  exact fee

theorem largeness (c : 6 ≤ C) (p : 0<N) (den : N*N ≤ C*d)
    (width : 2*N ≤ W) (large : stars C ≤ N) :
    4*(N*(N*N/rate C)) < d*(W/stars C) := by
  have v : N ≤ stars C*(W/stars C) := by
    have := Nat.mod_lt W (pos c)
    have := Nat.mod_add_div W (stars C)
    omega
  have u : 0<stars C*C := Nat.mul_pos (pos c) (by omega)
  have bound : stars C*C*4*(N*N/rate C) < N*N := by
    by_cases h : (N*N/rate C) = 0
    · rw [h,Nat.mul_zero]; exact Nat.mul_pos p p
    have y := Nat.mul_div_le (N*N) (rate C)
    change (stars C*C*4+1)*(N*N/rate C) ≤ N*N at y
    rw [Nat.add_mul,Nat.one_mul] at y
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h)) y
  apply Nat.lt_of_mul_lt_mul_left (a:=stars C*C)
  rw [show stars C*C*(4*(N*(N*N/rate C))) = stars C*C*4*(N*N/rate C)*N by ac_rfl,
    show stars C*C*(d*(W/stars C)) = C*d*(stars C*(W/stars C)) by ac_rfl]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bound p) (Nat.mul_le_mul den v)

/-- Rank-square hypotheses, with one upper bound C chosen before the grid
width parameter l. No cut, majority or surviving-center hypotheses. -/
structure Orchard (X : Book V M T) (R : List M) (s : List V) (L : List T)
    (g : List (RankGrid V M I)) (a b : M → V) (x y : M → Nat)
    (host : M → T) (C l J : Nat) : Prop where
  c : 6 ≤ C
  base : 0<l
  z : zeta C ≤ X.z
  den : X.D ≤ C
  count : g.length ≤ C
  large : stars C ≤ s.length
  depth : 2*s.length ≤ width C l J ∧ width C l J ≤ 4*s.length
  ample : s.length*s.length ≤ C*R.length
  clean : R.Nodup
  books : (L.flatMap X.rows).length ≤ R.length
  size : ∀ t∈L,24*C*l ≤ (X.sh t).length ∧ (X.sh t).length ≤ wide C*l
  slots : ∀e∈R, a e∈s ∧ b e∈s ∧ a e∈X.labels e ∧ b e∈X.labels e ∧
    x e≤C*s.length ∧ y e≤C*s.length ∧ host e∈L ∧ e∈X.rows (host e)
  unique : Unique R a b
  diam : ∀e∈R, ∀f∈R, host f = host e → a f = a e → x f ≤ x e + width C l 0
  cell : ∀e∈R, ∀f∈R, ∀j, j ≤ J → (e=f ∨ j=J) →
    ∃G∈g, ∃ d : I, ∃ books : List T, G.labels = X.labels ∧
      G.site R (J-j) d ⊆ books.flatMap X.rows ∧
      (books.flatMap X.rows).length ≤ C*(width C l j * width C l j) ∧
      (∀ v∈R, lane b y e (width C l j) v = true ∨
        lane a x f (width C l j) v = true ∨ j=J → G.rowCell (J-j) v = d) ∧
      ∀ i∈neighbors R b a y e (width C l j), ∀ v∈neighbors R a b x f (width C l j),
        G.crossCell (J-j) (i,v) = d

theorem Orchard.plan (p : Orchard X R s L g a b x y host C l J) :
    Plan X R s L g a b x y host (price C) (stars C) J (2*l) (C*s.length)
      (s.length*s.length/rate C) (width C l) (level l) := by
  have c := p.c
  have pos₀ := pos c
  refine ⟨p.clean,?_,p.unique,p.diam,?_,Nat.mul_pos (by decide)
    (Nat.mul_pos (by omega) (by omega)),pos₀,?_,
    Nat.le_trans (seed_cost c p.den (fun i h=>(p.size i h).1)) p.books,
    largeness c (Nat.lt_of_lt_of_le pos₀ p.large) p.ample p.depth.1 p.large,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨m,t,h,hb,xe,ye,ht,r⟩ := p.slots e he
    exact ⟨m,t,h,hb,xe,ye,ht,X.cover _ _ r h,X.cover _ _ r hb⟩
  · have u := Nat.mul_le_mul_left 2 (Nat.mul_le_mul p.count p.ample)
    unfold price
    rw [← Nat.mul_assoc C,← Nat.mul_assoc 2 (C*C)] at u
    exact u
  · have bound : C*s.length + width C l J ≤ (C+4)*s.length :=
      by rw [Nat.add_mul]; exact Nat.add_le_add_left p.depth.2 _
    have u := Nat.mul_le_mul_left (12*(C+4)) p.ample
    exact Nat.le_trans (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left s.length bound))
      (by
        unfold stars
        rw [show 12 * (s.length * ((C+4)*s.length)) = 12*(C+4)*(s.length*s.length) by ac_rfl,
          show 12*C*(C+4)*R.length = 12*(C+4)*(C*R.length) by ac_rfl]
        exact u)
  · intro j hj
    refine ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0<2) hj)),?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) (quota c l j)
  · intro j _
    have k : level l (j+1) = 2*level l j := by unfold level; rw [Nat.pow_succ];ac_rfl
    exact ⟨Nat.mul_le_mul_left _ (by omega : level l j ≤ level l (j+1)), by
      rw [k]; have := quota c l j;omega⟩
  · intro t ht
    simp only [level,Nat.pow_zero,Nat.mul_one]
    have hz : wide C < X.z := Nat.lt_of_lt_of_le (by unfold zeta;omega) p.z
    have b := Nat.lt_of_le_of_lt (p.size t ht).2 (Nat.mul_lt_mul_of_pos_right hz p.base)
    rw [Nat.mul_left_comm X.z 2]
    omega
  · intro e he f hf j hj side
    obtain ⟨G,m,d,L,r,sub,cap,h,w⟩ := p.cell e he f hf j hj side
    exact ⟨G,m,d,L,r,sub,Nat.lt_of_lt_of_le (spare c p.base p.den cap)
      (Nat.mul_le_mul_right _ p.z),h,w⟩

theorem Orchard.harvest (p : Orchard X R s L g a b x y host C l J) :
    ∃Z : List M, Z.Sublist R ∧ s.length*s.length < rate C*Z.length ∧
      ∃Y : Tree X {e // e∈Z}, (∀e, Y.host e = host e.val) ∧
      ∀m∈Z, ∃e, m∈X.rows (Y.host e) := by
  obtain ⟨Z,k,r,Y,h⟩ := p.plan.trees
  refine ⟨Z,k,?_,Y,h,?_⟩
  · rw [Nat.mul_comm (rate C)]
    exact (Nat.div_lt_iff_lt_mul (by unfold rate;omega : 0<rate C)).mp r
  intro m hm
  refine ⟨⟨m,hm⟩,?_⟩
  rw [h]
  exact (p.slots m (k.subset hm)).2.2.2.2.2.2.2

end Scale
end
end Array101.Palette
#print axioms Array101.Palette.Plan.trees
#print axioms Array101.Palette.Scale.tall
#print axioms Array101.Palette.Scale.Orchard.harvest
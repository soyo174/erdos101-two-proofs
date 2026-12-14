import PaletteStars101
namespace Array101.Palette
open Classical
noncomputable section
variable {V M T I : Type} {F R : List M} {a b : M → V} {o x y : M → Nat}
  {J B H W k n : Nat} {X : Book V M T} {s : List V}
  {host : M → T} {u q : Nat → Nat} {L : List T} {g : List (RankGrid V M I)}

def Unique (R : List M) (a b : M → V) :=
  ∀ e∈R, ∀ f∈R, a e = a f → b e = b f → e = f

theorem Unique.flip (h : Unique R a b) : Unique R b a :=
  fun e h₁ f h₂ u v => h e h₁ f h₂ v u

theorem Unique.label {e : M} {S : List M} (h : Unique R a b) (sub : S ⊆ R)
    (nd : S.Nodup) (key : ∀ f∈S, a f = a e) : (S.map b).Nodup := by
  induction S with
  | nil => simp
  | cons i l ih =>
    obtain ⟨p,r⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) r
      (fun j h=>key j (List.mem_cons_of_mem _ h))⟩
    intro m
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp m
    have z := List.mem_cons_of_mem i hj
    exact p (h j (sub z) i (sub List.mem_cons_self)
      ((key j z).trans (key i List.mem_cons_self).symm) eq ▸ hj)

theorem Unique.nbr (h : Unique R a b) (s : F.Sublist R) (nd : R.Nodup)
    (o : M → Nat) (e : M) (u : Nat) : (neighbors F a b o e u).Nodup :=
  h.label (e:=e) (List.Subset.trans List.filter_sublist.subset s.subset)
    ((nd.sublist s).sublist List.filter_sublist)
    (fun _ hf => (of_decide_eq_true (List.mem_filter.mp hf).2).1)

theorem Busy.size {i e} (h : Busy a o F B i e) (p : u J ≤ i) (b : M → V)
    (bp : 0<B) : u J/B ≤ (neighbors F a b o e (u J)).length := by
  rw [neighbors,List.length_map]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le _ _) (h _ p)) bp

theorem nested {e : M} {i j : Nat} (ij : i ≤ j) (sub : F ⊆ R) :
    neighbors F a b o e i ⊆ neighbors R a b o e j := by
  intro v hv
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv
  obtain ⟨fe,step⟩ := List.mem_filter.mp hf
  obtain ⟨c,l,r⟩ := of_decide_eq_true step
  exact List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨sub fe,decide_eq_true ⟨c,by omega,by omega⟩⟩,rfl⟩

structure Plan (X : Book V M T) (R : List M) (s : List V) (L : List T)
    (g : List (RankGrid V M I)) (a b : M → V) (x y : M → Nat)
    (host : M → T) (H B J k W n : Nat) (u q : Nat → Nat) : Prop where
  clean : R.Nodup
  slots : ∀e∈R, a e∈s ∧ b e∈s ∧ a e∈X.labels e ∧ b e∈X.labels e ∧
    x e≤W ∧ y e≤W ∧ host e∈L ∧ a e∈X.sh (host e) ∧ b e∈X.sh (host e)
  unique : Unique R a b
  diam : ∀e∈R, ∀f∈R, host f = host e → a f = a e → x f ≤ x e + u 0
  budget : 2 * (g.length * (s.length*s.length)) ≤ H * R.length
  hp : 0<H
  bp : 0<B
  big : 12 * (s.length * (W+u J)) ≤ B*R.length
  seeds : 12 * ((L.flatMap X.sh).length * k) ≤ R.length
  many : 4 * (s.length * n) < R.length * (u J/B)
  levels : ∀j, j≤J → u j ≤ u J ∧ 2*q j ≤ u j/B
  next : ∀j, j<J → u j ≤ u (j+1) ∧ q j + q (j+1) ≤ u j/B
  start : ∀t∈L, X.z*q 0+(X.sh t).length < X.z*k
  /- Physical grid input. At the coarsest level use an artificial whole-plane
     cell, absorbing all rows and their A×B intersections. -/
  cell : ∀e∈R, ∀f∈R, ∀j, j ≤ J → (e=f ∨ j=J) →
    ∃G∈g, ∃ d : I, ∃ books : List T, G.labels = X.labels ∧
      G.site R (J-j) d ⊆ books.flatMap X.rows ∧
      2 * X.D * H * (books.flatMap X.rows).length < X.z * (q j * (u j/B)) ∧
      (∀ v∈R, lane b y e (u j) v = true ∨ lane a x f (u j) v = true ∨ j=J →
        G.rowCell (J-j) v = d) ∧
      ∀ i∈neighbors R b a y e (u j), ∀ l∈neighbors R a b x f (u j),
        G.crossCell (J-j) (i,l) = d

def Planted (a b : M → V) (x y : M → Nat) (host : M → T) (F : List M)
    (B U k : Nat) (v : V) (e : M) : Prop :=
  e∈F ∧ Core a b x y host F B U k e ∧ v∈neighbors F a b x e U

variable {v : V} {e f : M} {j : Nat}

theorem Plan.bridge (p : Plan X R s L g a b x y host H B J k W n u q)
    (h : F.Sublist R) (cert : ∀G∈g, ∀i, i≤J → G.Safe H i R (RankGrid.pairs s s) F)
    (pe : Planted a b x y host F B (u J) k v e) (pf : Planted a b x y host F B (u J) k v f)
    (hj : j ≤ J) (mid : e = f ∨ j = J) :
    Nonempty (Bridge X (q j) (neighbors F b a y e (u j)) (neighbors F a b x f (u j))) := by
  have re := h.subset pe.1
  have rf := h.subset pf.1
  obtain ⟨G,G₀,d,book,view,sub,size,spot,cross⟩ := p.cell e re f rf j hj mid
  have cover : 2 * X.D * H * (book.flatMap X.rows).length <
      X.z*(q j * min (neighbors F b a y e (u j)).length (neighbors F a b x f (u j)).length) :=
    Nat.lt_of_lt_of_le size (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_min.mpr
      ⟨(pe.2.1.2.1.size (p.levels j hj).1 a p.bp),(pf.2.1.1.size (p.levels j hj).1 b p.bp)⟩)))
  refine ⟨(cert G G₀ (J-j) (by omega)).bridge
    (p.unique.flip.nbr h p.clean _ _ _) (p.unique.nbr h p.clean _ _ _)
    (b:=d) ?_ p.clean view book sub cover⟩
  intro i hi l hl
  have eq := cross i (nested (Nat.le_refl _) h.subset hi) l (nested (Nat.le_refl _) h.subset hl)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  obtain ⟨cf,ci⟩ := List.mem_filter.mp hc
  obtain ⟨tf,ti⟩ := List.mem_filter.mp ht
  have rc := h.subset cf
  have rt := h.subset tf
  refine ⟨List.mem_flatMap.mpr ⟨a c,(p.slots c rc).1,List.mem_map.mpr
    ⟨b t,(p.slots t rt).2.1,rfl⟩⟩,eq,?_⟩
  intro cut clear
  have same (i) (m:i∈F) (k:G.rowCell (J-j) i = d) : cut (a i) = cut (b i) := by
    have g₀ := clear i m (k.trans eq.symm)
    rw [view] at g₀
    exact Classical.byContradiction fun ne => g₀ (decide_eq_true
      ⟨a i,(p.slots i (h.subset m)).2.2.1,b i,(p.slots i (h.subset m)).2.2.2.1,ne⟩)
  have t₀ := same t tf (spot _ rt (.inr (.inl ti)))
  have c₀ := same c cf (spot _ rc (.inl ci))
  rw [(show b c = b e from (of_decide_eq_true ci).1)] at c₀
  rw [(show a t = a f from (of_decide_eq_true ti).1)] at t₀
  have ee : lane b y e (u j) e = true := decide_eq_true ⟨rfl,by omega,by omega⟩
  have e₀ := same e pe.1 (spot _ re (.inl ee))
  suffices z : cut (a e) = cut (a f) from c₀.trans (e₀.symm.trans (z.trans t₀))
  rcases mid with s | s
  · exact congrArg (fun i=>cut (a i)) s
  have top (i) (z: v∈neighbors F a b x i (u J)) : cut (a i) = cut v := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp z
    have k := (List.mem_filter.mp hw).1
    have y := same w k (spot w (h.subset k) (.inr (.inr s)))
    rw [(show a w = a i from (of_decide_eq_true (List.mem_filter.mp hw).2).1)] at y
    exact y
  exact (top e pe.2.2).trans (top f pf.2.2).symm

theorem Plan.grow (p : Plan X R s L g a b x y host H B J k W n u q)
    (h : F.Sublist R) (cert : ∀G∈g, ∀i, i≤J → G.Safe H i R (RankGrid.pairs s s) F)
    (Z : List M) (made : ∀ e∈Z, Planted a b x y host F B (u J) k v e) :
    ∃ Y : Tree X {e // e∈Z}, ∀e, Y.host e = host e.val := by
  let seed := fun e : {e // e∈Z} => (crowd a host F (host e.val) (a e.val)).map b
  have plant (e : {e // e∈Z}) := made e.val e.property
  have start (e : {e // e∈Z}) : host e.val∈L :=
    (p.slots _ (h.subset (plant e).1)).2.2.2.2.2.2.1
  have init (e : {e // e∈Z}) :
      (seed e).Nodup ∧ seed e ⊆ neighbors F a b x e.val (u 0) ∧ seed e ⊆ X.sh (host e.val) := by
    refine ⟨p.unique.label (e:=e.val) (List.Subset.trans List.filter_sublist.subset h.subset)
      ((p.clean.sublist h).sublist List.filter_sublist)
      (fun _ hf=>(of_decide_eq_true (List.mem_filter.mp hf).2).2),?_,?_⟩
    · intro i hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
      obtain ⟨m,c⟩ := List.mem_filter.mp hf
      obtain ⟨c₁,c₂⟩ := of_decide_eq_true c
      have d := h.subset (plant e).1
      have t := h.subset m
      exact List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨m,decide_eq_true
        ⟨c₂,p.diam _ d _ t c₁ c₂,p.diam _ t _ d c₁.symm c₂.symm⟩⟩,rfl⟩
    · intro i hi
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
      obtain ⟨m,c⟩ := List.mem_filter.mp hf
      rw [← (of_decide_eq_true c).1]
      exact (p.slots _ (h.subset m)).2.2.2.2.2.2.2.2
  have large (e : {e // e∈Z}) : X.z * q 0 + (X.sh (host e.val)).length <
      X.z * (seed e).length := by
    unfold seed
    rw [List.length_map]
    exact Nat.lt_of_lt_of_le (p.start _ (start e)) (Nat.mul_le_mul_left _ (plant e).2.1.2.2)
  refine ⟨⟨J,q,(fun e j => neighbors F b a y e.val (u j)),
    (fun e j => neighbors F a b x e.val (u j)),(fun e => host e.val),?_,?_,
    (fun e j _ => p.unique.flip.nbr h p.clean _ _ _),
    (fun _ j hj => nested (p.next j hj).1 (List.Subset.refl F)),?_,?_,seed,init,large⟩,fun _=>rfl⟩
  · intro e j hj
    have m := p.levels j hj
    exact Nat.le_min.mpr ⟨Nat.le_trans m.2 ((plant e).2.1.2.1.size m.1 a p.bp),
      Nat.le_trans m.2 ((plant e).2.1.1.size m.1 b p.bp)⟩
  · exact fun e _ hj => Classical.choice (p.bridge h cert (plant e) (plant e) hj (.inl rfl))
  · exact fun e j hj => Nat.le_trans (p.next j hj).2
      ((plant e).2.1.2.1.size (p.levels j (Nat.le_of_lt hj)).1 a p.bp)
  · exact fun e f => Classical.choice
      (p.bridge h cert (plant e) (plant f) (Nat.le_refl _) (.inr rfl))

/-- A single dense list of original marks forces the same value at its host
templates for *every* test with few exceptional labels per template.
The geometric input and all size inequalities are explicit in Plan. -/
theorem Plan.palette (p : Plan X R s L g a b x y host H B J k W n u q) :
    ∃Z : List M, Z.Sublist R ∧ n < Z.length ∧
      ∀{Ω : Type} {test : V → Ω} {out : T → Ω}, Agree X test out →
        ∀e∈Z, ∀f∈Z, out (host e) = out (host f) := by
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
  refine ⟨Z,z.trans h,sz,?_⟩
  intro Ω test out agree e he f hf
  have t := Y.simultaneous agree ⟨e,he⟩ ⟨f,hf⟩
  rw [r,r] at t
  exact t
end
end Array101.Palette
#print axioms Array101.Palette.Plan.bridge
#print axioms Array101.Palette.Plan.grow
#print axioms Array101.Palette.Plan.palette
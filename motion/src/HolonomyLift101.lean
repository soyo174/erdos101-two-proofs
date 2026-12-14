import HolonomyGraph101

/- The weighted case uses both horizontal and vertical coordinates.
Normalize each subfamily separately. Adapted locally from the corresponding
Aperture101 point-incidence and pinning arguments. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101 Slot
set_option maxHeartbeats 1000000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}
  [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x y w : V → K} {R : K} {n : Nat}

theorem calibrate (s : List V) (x y w : V → K) (hp : ∀ i, 0 < w i) :
    ∃ u v : K, ∀ i ∈ s, ∀ j ∈ s,
      w i*(u*x i + y i + v) = w j*(u*x j + y j + v) →
      x i = x j ∧ y i = y j := by
  obtain ⟨u,hu⟩ := project s x y
  let f := fun i => u*x i + y i
  obtain ⟨v,hv⟩ := project s w (fun i => w i * f i)
  refine ⟨u,v,?_⟩
  intro i hi j hj eq
  have k : v*w i + w i * f i = v*w j + w j * f j := by unfold f; grind
  obtain ⟨we,pe⟩ := hv i hi j hj k
  rw [← we] at pe
  have nz : w i ≠ 0 := by have := hp i; grind
  have ze : w i * (f i - f j) = 0 := by grind
  exact hu _ hi _ hj (show f i = f j by grind)

theorem score {a b c u v p q z : K} (gap : a + 1 ≤ b)
    (la : z*(c-b) = p*(b-a)) (lb : z*(c-a) = q*(b-a)) :
    -(p*(u*a+v))+q*(u*b+v)=z*(u*c+v) := by
  have nz : b-a ≠ 0 := by grind
  have prod : (-(p*(u*a+v))+q*(u*b+v)-z*(u*c+v))*(b-a)=0 := by grind
  grind

theorem coded (hs : Ground r s t) (gap : Gap r t x) (sp : Spread s x y)
    (fl : Flat r t x y) (sc : Scale r t x w) : CodeSheet r s t K := by
  let m := fun e => (y (r.B e)-y (r.A e))/(x (r.B e)-x (r.A e))
  let l := fun e => (m e,y (r.A e)-m e*x (r.A e))
  have dm (e) (he : e ∈ t) : m e * (x (r.B e)-x (r.A e)) = y (r.B e)-y (r.A e) := by
    have := (gap e he e he).1
    exact Field.div_mul_cancel (by grind)
  have inc (e) (he : e ∈ t) :
      On x y (l e) (r.A e) ∧ On x y (l e) (r.B e) ∧
      On x y (l e) (r.C e) ∧ On x y (l e) (r.D e) := by
    have hh := dm e he
    have go (k : V) (u : Cross x y (r.A e) (r.B e) k) : On x y (l e) k := by
      have := (gap e he e he).1
      unfold Cross at u
      unfold On
      dsimp only [l]
      have ne : x (r.B e)-x (r.A e) ≠ 0 := by grind
      have ze : (y k - (m e*x k + (y (r.A e)-m e*x (r.A e)))) *
          (x (r.B e) - x (r.A e)) = 0 := by grind
      grind
    refine ⟨?_,?_,go _ (fl e he).1,go _ (fl e he).2⟩
    · unfold On; dsimp only [l]; grind
    · unfold On; dsimp only [l]; grind
  obtain ⟨u,v,sep⟩ := calibrate s x y w sc.1
  let z := fun i => w i*(u*x i+y i+v)
  refine ⟨x,y,l,fun i => -z i,z,z,gap,sp,inc,?_,?_⟩
  · intro e he
    obtain ⟨aa,bb,cc,_⟩ := inc e he
    have eq := score (u:=u+(l e).1) (v:=(l e).2+v) (gap e he e he).1
      (sc.2 _ _ _ _ (.ca e he)) (sc.2 _ _ _ _ (.cb e he))
    dsimp only [z]
    unfold On at aa bb cc
    rw [aa,bb,cc]
    grind
  · intro e he f hf same eq
    obtain ⟨xc,yc⟩ := sep _ (hs e he).2.2.1 _ (hs f hf).2.2.1 eq
    obtain ⟨a1,_,c1,_⟩ := inc e he
    obtain ⟨a2,_,c2,_⟩ := inc f hf
    unfold On at a1 a2 c1 c2
    rw [← same] at a2
    rw [← xc, ← yc] at c2
    have re := gap e he e he
    have ne : x (r.C e)-x (r.A e) ≠ 0 := by grind
    have ze : ((l e).1 - (l f).1)*(x (r.C e)-x (r.A e)) = 0 := by grind
    have eq' : (l e).1 = (l f).1 := by grind
    exact Prod.ext eq' (by rw [eq'] at a1; grind)


theorem Trace.smooth {a b : V} {u : List V} {p q : List (V × V)}
    (tr : Trace r t a b u p q) (gr : Ground r s t) (g : Slot V → K) :
    Smooth (slots s) g (fun z => eval (x₀ z) p) ∧
    Smooth (slots s) g (fun z => eval (x₀ z) q) := by
  have cx (i : V) (hi : i ∈ s) : Smooth (slots s) g (fun z => x₀ z i) := by
    exact coord (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨i,hi,rfl⟩)))))
  induction tr with
  | nil => exact ⟨constant 1,constant 1⟩
  | @cons a b c P Q v p q l _ ih =>
    cases P; cases Q
    obtain ⟨_,_,aa,ab,ba,bb⟩ := l.inside gr
    exact ⟨((cx _ aa).sub (cx _ ab)).mul ih.1,((cx _ ba).sub (cx _ bb)).mul ih.2⟩

def Mild (r : Row V E) (s : List V) (t : List E) (R : K) (n : Nat) (ε : K) :=
  ∃ x y : V → K, Gap r t x ∧ (∀ i ∈ s, Box R (x i)) ∧
    (∀ u : List V, u.Nodup → u ⊆ s → 5 ≤ u.length → Spread u x y) ∧
    Flat r t x y ∧ Calm r t x n ε

theorem Mild.mono {ε δ : K} (h : Mild r s t R n ε) (h' : ε ≤ δ) : Mild r s t R n δ := by
  obtain ⟨x,y,g,b,p,f,q⟩ := h
  exact ⟨x,y,g,b,p,f,q.widen h'⟩

def PinData (r : Row V E) (s : List V) (t : List E) (R : K) (n : Nat) (o : E)
    (ε : K) (g : Slot V → K) : Prop :=
  (∀ i ∈ slots s, Box (2*R+1) (g i)) ∧
  Gap r t (x₀ g) ∧ Flat r t (x₀ g) (y₀ g) ∧
  g (Y (r.A o)) = 0 ∧ g (Y (r.B o)) = 0 ∧
  (∃ k ∈ s, g (Y k) = 1 ∨ g (Y k) = -1) ∧ Calm r t (x₀ g) n ε

theorem Mild.center {ε : K} {o : E} (h : Mild r s t R n ε) (ho : o ∈ t)
    (nd : s.Nodup) (hs : 5 ≤ s.length) (hp : 0 < R) :
    ∃ g, PinData r s t R n o ε g := by
  obtain ⟨x,y,g,b,p,f,c⟩ := h
  have right := (g o ho o ho).1
  obtain ⟨z,fz,az,bz,nz,ez⟩ :=
    rescale f (p s nd (fun _ h => h) hs) (show x (r.A o) ≠ x (r.B o) by grind)
  refine ⟨pack x z 0,?_,g,fz,az,bz,ez,c⟩
  intro i hi
  rcases List.mem_cons.mp hi with h|h
  · subst i; dsimp [pack,Box]; grind
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (b j hj).widen (by grind)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (nz j hj).widen (by grind)

theorem close (cp : Supremum K) (gr : Ground r s t)
    (ex : ∀ ε : K, 0 < ε → Mild r s t R n ε)
    (nd : s.Nodup) (hs : 5 ≤ s.length) (cap : s.length ≤ n)
    {o : E} (ho : o ∈ t) (rp : 0 < R) : CodeSheet r s t K := by
  have mono : ∀ ε δ : K, 0 < ε → ε ≤ δ → ∀ x,
      PinData r s t R n o ε x → PinData r s t R n o δ x := by
    intro ε δ _ ed x hx
    obtain ⟨b,g,f,x,y,u,q⟩ := hx
    exact ⟨b,g,f,x,y,u,q.widen ed⟩
  obtain ⟨a,ha⟩ := pin cp mono (fun ε ep => (ex ε ep).center ho nd hs rp)
    (slots s) (2*R+1) (fun _ _ _ h => h.1)
  have mx (i : V) (hi : i ∈ s) : X i ∈ slots s := by
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩))))
  have my (i : V) (hi : i ∈ s) : Y i ∈ slots s := by
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))))
  have cx (i : V) (hi : i ∈ s) := coord (a:=a) (mx i hi)
  have cy (i : V) (hi : i ∈ s) := coord (a:=a) (my i hi)
  have gc (i j : V) (hi : i ∈ s) (hj : j ∈ s)
      (u : ∀ x : V → K, Gap r t x → x i + 1 ≤ x j) :
      x₀ a i + 1 ≤ x₀ a j := by
    have lb := ha.le ((constant 1).sub ((cx j hj).sub (cx i hi))) (by
      intro ε hp x hx
      have hh := u _ hx.2.1
      unfold x₀ at hh; grind)
    unfold x₀; grind
  have gap : Gap r t (x₀ a) := by
    intro e he f hf
    obtain ⟨a1,b1,c1,_⟩ := gr e he
    obtain ⟨_,b2,c2,d2⟩ := gr f hf
    exact ⟨gc _ _ a1 b2 (fun _ g => (g e he f hf).1),
      gc _ _ b1 c2 (fun _ g => (g e he f hf).2.1),
      gc _ _ c1 d2 (fun _ g => (g e he f hf).2.2)⟩
  have co (e : E) (he : e ∈ t) (k : V) (hk : k ∈ s)
      (h : k = r.C e ∨ k = r.D e) : Cross (x₀ a) (y₀ a) (r.A e) (r.B e) k := by
    obtain ⟨m,n,_⟩ := gr e he
    refine ha.equal (((cy k hk).sub (cy _ m)).mul ((cx _ n).sub (cx _ m)))
      (((cx k hk).sub (cx _ m)).mul ((cy _ n).sub (cy _ m))) ?_
    intro ε ep x hx
    have h0 : Cross (x₀ x) (y₀ x) (r.A e) (r.B e) k := by
      rcases h with rfl|rfl
      · exact (hx.2.2.1 _ he).1
      · exact (hx.2.2.1 _ he).2
    unfold Cross x₀ y₀ at h0
    unfold Box; grind
  have fl : Flat r t (x₀ a) (y₀ a) := fun e he =>
    ⟨co e he _ (gr e he).2.2.1 (.inl rfl),co e he _ (gr e he).2.2.2 (.inr rfl)⟩
  have ai : a (Y (r.A o)) = 0 := ha.equal (cy _ (gr o ho).1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.1
    unfold Box; grind)
  have bj : a (Y (r.B o)) = 0 := ha.equal (cy _ (gr o ho).2.1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.2.1
    unfold Box; grind)
  have sp : Spread s (x₀ a) (y₀ a) := by
    intro l
    apply Classical.byContradiction
    intro bad
    have all (i) (hi : i ∈ s) : a (Y i) = l.1 * a (X i) + l.2 := by
      apply Classical.byContradiction
      intro no
      exact bad ⟨i,hi,no⟩
    have nn := (gap o ho o ho).1
    unfold x₀ at nn
    have left := all _ (gr o ho).1
    have right := all _ (gr o ho).2.1
    have ze : l.1 * (a (X (r.A o)) - a (X (r.B o))) = 0 := by grind
    have nz : a (X (r.A o)) - a (X (r.B o)) ≠ 0 := by grind
    have z0 : l.1 = 0 := by grind
    have z1 : l.2 = 0 := by grind
    obtain ⟨ε,ep,e2⟩ := scale_down (w:=(2:K)) (by grind) OrderedRing.zero_lt_one
    obtain ⟨x,hx,close⟩ := ha ε ep
    obtain ⟨k,hk,huk⟩ := hx.2.2.2.2.2.1
    have bd := close _ (my k hk)
    have yy := all k hk
    unfold Box at bd; grind
  have fair : Calm r t (x₀ a) n 0 := by
    intro i w p q tr len
    obtain ⟨l,r⟩ := tr.smooth gr a
    have eq := ha.equal l r (fun _ _ _ h => h.2.2.2.2.2.2 _ _ _ _ tr len)
    unfold Box; grind
  obtain ⟨w,hw⟩ := fair.scale gr gap cap
  exact coded gr gap sp fl hw

theorem hereditary (cp : Supremum K) (hp : 0 < R) (cap : s.length ≤ n)
    (ok : ∀ ε : K, 0 < ε → Mild r s t R n ε) : Hereditary r s t K := by
  intro u v un us vt hu gr o ho
  refine close cp gr ?_ un hu (Nat.le_trans (un.length_le_of_subset us) cap) ho hp
  intro ε ep
  obtain ⟨x,y,g,b,p,f,q⟩ := ok ε ep
  exact ⟨x,y,fun e he i hi => g _ (vt he) _ (vt hi),fun i hi => b _ (us hi),
    fun z nd sub len => p z nd (fun _ h => us (sub h)) len,
    fun e he => f _ (vt he),fun _ _ _ _ tr => q _ _ _ _ (tr.mono vt)⟩

variable {u : List V} {v : List E} {ε : K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mild.transfer (h : Mild r u v R n ε) (gr : Ground r s t)
    (gr' : Ground r u v) (eq : face r s t = face r u v) : Mild r s t R n ε := by
  obtain ⟨f,mem,inj,re⟩ := transport gr gr' eq
  obtain ⟨x,y,g,b,p,fl,q⟩ := h
  refine ⟨fun i => x (f i),fun i => y (f i),?_,fun i hi => b _ (mem i hi),?_,?_,?_⟩
  · intro e he j hj
    obtain ⟨e',he',ae,be,ce,_⟩ := re e he
    obtain ⟨j',hj',_,bj,cj,dj⟩ := re j hj
    simpa only [ae,be,ce,bj,cj,dj] using g _ he' _ hj'
  · intro l hn sub len
    have nodup : (l.map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne same => ne (inj i (sub hi) j (sub hj) same)) hn
    have inside : l.map f ⊆ u := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact mem _ (sub hk)
    intro line
    obtain ⟨i,hi,off⟩ := p (l.map f) nodup inside (by simpa using len) line
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,hj,off⟩
  · intro e he
    obtain ⟨e',he',ae,be,ce,de⟩ := re e he
    simpa only [Cross,ae,be,ce,de] using fl _ he'
  · exact q.map re

/-- A uniform envelope `R` is required for each fixed size, not for all sizes.
Density, ThinLines and physical labels are preserved as arbitrary `keep` data. -/
theorem extract (cp : Supremum K) (hp : 0 < R) (n : Nat)
    (keep : List V → List E → Prop)
    (supply : ∀ ε : K, 0 < ε → ∃ (s : List V) (t : List E),
      keep s t ∧ Ground r s t ∧ s.length ≤ n ∧ t.length ≤ n^2 ∧ Mild r s t R n ε) :
    ∃ (s : List V) (t : List E), keep s t ∧ Ground r s t ∧ Hereditary r s t K := by
  let p := fun a (ε : K) => ∃ (s : List V) (t : List E), keep s t ∧ Ground r s t ∧
    s.length ≤ n ∧ face r s t = a ∧ Mild r s t R n ε
  have mon : ∀ i ∈ faces n, ∀ δ ε, 0 < δ → δ ≤ ε → p i δ → p i ε := by
    intro i _ δ ε _ le' hi
    obtain ⟨s,t,k,g,z,eq,u⟩ := hi
    exact ⟨s,t,k,g,z,eq,u.mono le'⟩
  have hit : ∀ ε : K, 0 < ε → ∃ a ∈ faces n, p a ε := by
    intro ε ep
    obtain ⟨s,t,k,g,hs,ht,u⟩ := supply ε ep
    exact ⟨face r s t,face_list hs ht g,s,t,k,g,hs,rfl,u⟩
  obtain ⟨a,_,all⟩ := cofinal (faces n) p mon hit
  obtain ⟨s,t,k,g,z,eq,_⟩ := all 1 OrderedRing.zero_lt_one
  refine ⟨s,t,k,g,hereditary cp hp z ?_⟩
  intro ε ep
  obtain ⟨u,v,_,g',_,eq',w⟩ := all ε ep
  exact w.transfer g g' (eq.trans eq'.symm)

end Array101.Hol

#print axioms Array101.Hol.coded
#print axioms Array101.Hol.close
#print axioms Array101.Hol.hereditary
#print axioms Array101.Hol.extract

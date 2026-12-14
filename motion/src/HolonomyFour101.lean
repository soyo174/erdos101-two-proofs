import HolonomyLift101
import HolonomyPack101
/- A hub is the A label of the large physical fan. Paths to every C
   then have exactly one step; to every A or B, exactly two. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101 Slot
noncomputable section
set_option maxHeartbeats 1200000
variable {V E K : Type} {r : Row V E} {s u : List V} {t v : List E}
  [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x y w : V → K} {R δ ε : K}

def Fan (r : Row V E) (t : List E) :=
  ∃ a, ∀ e ∈ t, ∃ f ∈ t, r.A f = a ∧ r.C f = r.C e

def Four (r : Row V E) (t : List E) (x : V → K) (δ : K) :=
  ∀ a v p q, Trace r t a a v p q → v.length = 4 → Box δ (eval x p - eval x q)

def isC (r : Row V E) (t : List E) (i : V) := ∃ e ∈ t, r.C e = i
def active (r : Row V E) (t : List E) (i : V) :=
  ∃ e ∈ t, r.A e = i ∨ r.B e = i ∨ r.C e = i

def level (r : Row V E) (t : List E) (i : V) :=
  if isC r t i then 1 else 2

def base (r : Row V E) (t : List E) (z i : V) :=
  if active r t i then z else i

theorem Fan.paths (hub : Fan r t) (g : Gap r t x) :
    ∃ z, ∀ i : V, ∃ v p q, (active r t i → v.length = level r t i) ∧
      Trace r t (base r t z i) i v p q := by
  obtain ⟨z,hz⟩ := hub
  refine ⟨z,?_⟩
  intro i
  by_cases fi : active r t i
  · rw [show base r t z i = z from if_pos fi]
    obtain ⟨e,he,h⟩ := fi
    obtain ⟨f,hf,fa,fc⟩ := hz e he
    have leg := Leg.ac (r:=r) f hf
    rw [fa,fc] at leg
    rcases h with rfl|rfl|rfl
    · have no : ¬isC r t (r.A e) := by
        rintro ⟨b,hb,k⟩
        have := g e he e he
        have := g e he b hb
        grind
      exact ⟨_,_,_,fun _ => by simp [level,no],.cons leg (.cons (.ca e he) (.nil _))⟩
    · have no : ¬isC r t (r.B e) := by
        rintro ⟨b,hb,k⟩
        have := g e he b hb
        grind
      exact ⟨_,_,_,fun _ => by simp [level,no],.cons leg (.cons (.cb e he) (.nil _))⟩
    · have yes : isC r t (r.C e) := ⟨e,he,rfl⟩
      exact ⟨_,_,_,fun _ => by simp [level,yes],.cons leg (.nil _)⟩
  · rw [show base r t z i = i from if_neg fi]
    exact ⟨[],[],[],fun u => (fi u).elim,.nil _⟩

theorem Leg.depth {a b : V} {P Q : V × V} (edge : Leg r t a b P Q) (g : Gap r t x) :
    active r t a ∧ active r t b ∧ level r t a + level r t b = 3 := by
  have arith (e : E) (he : e ∈ t) :
      active r t (r.A e) ∧ active r t (r.B e) ∧ active r t (r.C e) ∧
      level r t (r.A e) = 2 ∧ level r t (r.B e) = 2 ∧ level r t (r.C e) = 1 := by
    have no₁ : ¬isC r t (r.A e) := by
      rintro ⟨b,hb,k⟩
      have := g e he e he
      have := g e he b hb
      grind
    have no₂ : ¬isC r t (r.B e) := by
      rintro ⟨b,hb,k⟩
      have := g e he b hb
      grind
    have yes : isC r t (r.C e) := ⟨e,he,rfl⟩
    exact ⟨⟨e,he,.inl rfl⟩,⟨e,he,.inr (.inl rfl)⟩,⟨e,he,.inr (.inr rfl)⟩,
      if_neg no₁, if_neg no₂, if_pos yes⟩
  cases edge <;> rename_i e he <;> have := arith e he <;> grind

theorem Four.scale (h : Four r t x 0) (hub : Fan r t) (gap : Gap r t x) :
    ∃ w, Scale r t x w := by
  obtain ⟨z,step⟩ := hub.paths gap
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice step
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice hu
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice hp
  let w := fun i => eval x (p i) / eval x (q i)
  have bp (i : V) := (hq i).2.pos gap
  have de (i : V) : w i * eval x (q i) = eval x (p i) :=
    Field.div_mul_cancel (by have := (bp i).2; grind)
  refine ⟨w,?_,?_⟩
  · intro i
    have a := de i
    have b := bp i
    by_cases t : w i ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right t (Std.le_of_lt b.2)
      grind
    · grind
  · intro a b P Q edge
    obtain ⟨v,hv,back⟩ := (hq b).2.rev
    have path := (hq a).2.join ((Trace.cons edge (.nil _)).join back)
    obtain ⟨ea,eb,size⟩ := edge.depth gap
    simp only [base,if_pos ea,if_pos eb] at path
    have len : (u a ++ ([a] ++ v)).length = 4 := by
      rw [List.length_append,List.length_append,hv,(hq a).1 ea,(hq b).1 eb]
      simp only [List.length_cons,List.length_nil]
      omega
    have val := h _ _ _ _ path len
    cases P; cases Q
    simp only [eval_join,eval_rev,eval] at val
    have sa := de a
    have sb := de b
    have ca := (bp a).2
    have cb := (bp b).2
    exact pullThrough ca cb sa sb val


theorem Four.widen {ε : K} (h : Four r t x δ) (le : δ ≤ ε) : Four r t x ε :=
  fun _ _ _ _ tr len => (h _ _ _ _ tr len).widen le

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Four.map {t' : List E} {f : V → V} (h : Four r t' x δ) (m : Morph r t t' f) :
    Four r t (fun i => x (f i)) δ := by
  intro a v p q tr len
  have z := h _ _ _ _ (tr.relabel m) (by simpa using len)
  rwa [eval_map,eval_map] at z

def Patch (r : Row V E) (s : List V) (t : List E) (R : K) (ε : K) :=
  ∃ x y : V → K, Gap r t x ∧ (∀ i ∈ s, Box R (x i)) ∧
    (∀ u : List V, u.Nodup → u ⊆ s → 5 ≤ u.length → Spread u x y) ∧
    Flat r t x y ∧ Four r t x ε

theorem Patch.mono {ε δ : K} (h : Patch r s t R ε) (h' : ε ≤ δ) : Patch r s t R δ := by
  obtain ⟨x,y,g,b,p,f,q⟩ := h
  exact ⟨x,y,g,b,p,f,q.widen h'⟩


/-- The complete horizontal chart and tests survive the pin. Only the
subfamily's ordinates, and not its ambient complement, are normalized. -/
def PinPatch (r : Row V E) (s u : List V) (t v : List E) (R : K) (o : E)
    (ε : K) (g : Slot V → K) : Prop :=
  (∀ i ∈ slots s, Box (2*R+1) (g i)) ∧
  Gap r t (x₀ g) ∧ Flat r v (x₀ g) (y₀ g) ∧
  g (Y (r.A o)) = 0 ∧ g (Y (r.B o)) = 0 ∧
  (∃ k ∈ u, g (Y k) = 1 ∨ g (Y k) = -1) ∧ Four r t (x₀ g) ε

theorem Patch.center {o : E} (h : Patch r s t R ε)
    (us : u ⊆ s) (vt : v ⊆ t) (gr : Ground r u v) (ho : o ∈ v)
    (nd : u.Nodup) (hu : 5 ≤ u.length) (hp : 0 < R) :
    ∃ g, PinPatch r s u t v R o ε g := by
  obtain ⟨x,y,g,b,p,f,c⟩ := h
  have right := (g o (vt ho) o (vt ho)).1
  have fl : Flat r v x y := fun e he => f _ (vt he)
  obtain ⟨z,fz,az,bz,nz,ez⟩ :=
    rescale fl (p u nd us hu) (show x (r.A o) ≠ x (r.B o) by grind)
  let w := fun i => if i ∈ u then z i else 0
  have same (i : V) (m : i ∈ u) : w i = z i := if_pos m
  have all (i : V) : Box 1 (w i) := by
    by_cases q : i ∈ u
    · rw [same i q]; exact nz _ q
    · rw [show w i = 0 from if_neg q]; unfold Box; grind
  have sub : Flat r v x w := by
    intro e he
    obtain ⟨a,b,c,d⟩ := gr e he
    simpa only [Cross,same _ a,same _ b,same _ c,same _ d] using fz e he
  obtain ⟨k,hk,max⟩ := ez
  refine ⟨pack x w 0,?_,g,sub,(same _ (gr o ho).1).trans az,(same _ (gr o ho).2.1).trans bz,
    ⟨k,hk,?_⟩,c⟩
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i; dsimp [pack,Box]; grind
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact (b j hj).widen (by grind)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact (all j).widen (by grind)
  · change w k = 1 ∨ w k = -1
    rwa [same _ hk]

theorem Patch.hereditary (cp : Supremum K) (gr : Ground r s t) (hub : Fan r t)
    (rp : 0 < R) (ex : ∀ ε : K, 0 < ε → Patch r s t R ε) : Hereditary r s t K := by
  intro u v un us vt hu gr' o ho
  have mono : ∀ ε δ : K, 0 < ε → ε ≤ δ → ∀ x,
      PinPatch r s u t v R o ε x → PinPatch r s u t v R o δ x := by
    intro ε δ _ ed x hx
    obtain ⟨b,g,f,x,y,u,q⟩ := hx
    exact ⟨b,g,f,x,y,u,q.widen ed⟩
  obtain ⟨a,ha⟩ := pin cp mono (fun ε ep => (ex ε ep).center us vt gr' ho un hu rp)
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
  have co (e : E) (he : e ∈ v) (k : V) (hk : k ∈ s)
      (h : k = r.C e ∨ k = r.D e) : Cross (x₀ a) (y₀ a) (r.A e) (r.B e) k := by
    obtain ⟨m,n,_⟩ := gr e (vt he)
    refine ha.equal (((cy k hk).sub (cy _ m)).mul ((cx _ n).sub (cx _ m)))
      (((cx k hk).sub (cx _ m)).mul ((cy _ n).sub (cy _ m))) ?_
    intro ε ep x hx
    have h0 : Cross (x₀ x) (y₀ x) (r.A e) (r.B e) k := by
      rcases h with rfl|rfl
      · exact (hx.2.2.1 _ he).1
      · exact (hx.2.2.1 _ he).2
    unfold Cross x₀ y₀ at h0
    unfold Box; grind
  have fl : Flat r v (x₀ a) (y₀ a) := fun e he =>
    ⟨co e he _ ((gr e (vt he)).2.2.1) (.inl rfl),co e he _ ((gr e (vt he)).2.2.2) (.inr rfl)⟩
  have ai : a (Y (r.A o)) = 0 := ha.equal (cy _ (gr o (vt ho)).1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.1
    unfold Box; grind)
  have bj : a (Y (r.B o)) = 0 := ha.equal (cy _ (gr o (vt ho)).2.1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.2.1
    unfold Box; grind)
  have sp : Spread u (x₀ a) (y₀ a) := by
    intro l
    apply Classical.byContradiction
    intro bad
    have all (i) (hi : i ∈ u) : a (Y i) = l.1 * a (X i) + l.2 := by
      apply Classical.byContradiction
      intro no
      exact bad ⟨i,hi,no⟩
    have nn := (gap o (vt ho) o (vt ho)).1
    unfold x₀ at nn
    have left := all _ (gr' o ho).1
    have right := all _ (gr' o ho).2.1
    have ze : l.1 * (a (X (r.A o)) - a (X (r.B o))) = 0 := by grind
    have nz : a (X (r.A o)) - a (X (r.B o)) ≠ 0 := by grind
    have z0 : l.1 = 0 := by grind
    have z1 : l.2 = 0 := by grind
    obtain ⟨ε,ep,e2⟩ := scale_down (w:=(2:K)) (by grind) OrderedRing.zero_lt_one
    obtain ⟨x,hx,close⟩ := ha ε ep
    obtain ⟨k,hk,huk⟩ := hx.2.2.2.2.2.1
    have bd := close _ (my k (us hk))
    have yy := all k hk
    unfold Box at bd; grind
  have fair : Four r t (x₀ a) 0 := by
    intro i w p q tr len
    obtain ⟨l,r⟩ := tr.smooth gr a
    have eq := ha.equal l r (fun _ _ _ h => h.2.2.2.2.2.2 _ _ _ _ tr len)
    unfold Box; grind
  obtain ⟨w,hw⟩ := fair.scale hub gap
  refine coded gr' (fun _ e _ b => gap _ (vt e) _ (vt b)) sp fl (w:=w) ⟨hw.1,?_⟩
  intro a b P Q edge
  obtain ⟨e,he,run⟩ := edge.source
  exact hw.2 _ _ _ _ (run _ (vt he))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Patch.transfer (h : Patch r u v R ε) (gr : Ground r s t)
    (gr' : Ground r u v) (eq : face r s t = face r u v) : Patch r s t R ε := by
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
theorem extract4 (cp : Supremum K) (hp : 0 < R) (n : Nat)
    (keep : List V → List E → Prop)
    (supply : ∀ ε : K, 0 < ε → ∃ (s : List V) (t : List E),
      keep s t ∧ Fan r t ∧ Ground r s t ∧ s.length ≤ n ∧ t.length ≤ n^2 ∧ Patch r s t R ε) :
    ∃ (s : List V) (t : List E), keep s t ∧ Fan r t ∧ Ground r s t ∧ Hereditary r s t K := by
  let p := fun a (ε : K) => ∃ (s : List V) (t : List E), keep s t ∧ Fan r t ∧ Ground r s t ∧
    s.length ≤ n ∧ face r s t = a ∧ Patch r s t R ε
  have mon : ∀ i ∈ faces n, ∀ δ ε, 0 < δ → δ ≤ ε → p i δ → p i ε := by
    intro i _ δ ε _ le' hi
    obtain ⟨s,t,k,hub,g,z,eq,u⟩ := hi
    exact ⟨s,t,k,hub,g,z,eq,u.mono le'⟩
  have hit : ∀ ε : K, 0 < ε → ∃ a ∈ faces n, p a ε := by
    intro ε ep
    obtain ⟨s,t,k,hub,g,hs,ht,u⟩ := supply ε ep
    exact ⟨face r s t,face_list hs ht g,s,t,k,hub,g,hs,rfl,u⟩
  obtain ⟨a,_,all⟩ := cofinal (faces n) p mon hit
  obtain ⟨s,t,k,hub,g,z,eq,_⟩ := all 1 OrderedRing.zero_lt_one
  refine ⟨s,t,k,hub,g,Patch.hereditary cp g hub hp ?_⟩
  intro ε ep
  obtain ⟨u,v,_,_,g',_,eq',w⟩ := all ε ep
  exact w.transfer g g' (eq.trans eq'.symm)


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Discord (r : Row V E) (x : V → K) (δ : K) (t : List E) :=
  ∃ a v p q, Trace r t a a v p q ∧ v.length = 4 ∧
    ¬ Box δ (eval x p - eval x q)

theorem discord_short (h : ¬Four r t x δ) :
    ∃ k : List E, k ⊆ t ∧ 0 < k.length ∧ k.length ≤ 4 ∧ Discord r x δ k := by
  unfold Four at h
  have bad : Discord r x δ t := by
    apply Classical.byContradiction
    intro stop
    exact h fun a v p q tr len =>
      Classical.byContradiction (fun no => stop ⟨a,v,p,q,tr,len,no⟩)
  obtain ⟨a,v,p,q,tr,len,no⟩ := bad
  obtain ⟨k,kt,l,ok⟩ := tr.support
  refine ⟨k,kt,?_,by omega,a,v,p,q,ok k (fun _ i => i),len,no⟩
  omega


section Pack
variable {N D B : Nat} {W : List E → Prop}

theorem collect4 (nd : t.Nodup) (dense : N ≤ D*t.length)
    (cond : ∀ F, F.Sublist t → N ≤ 2*D*F.length →
      ∃ l : List E, l ⊆ F ∧ W l ∧ ¬Four r l x δ)
    (mono : ∀ l k, k ⊆ l → W l → W k) :
    ∃ M, Fitting t (fun k => W k ∧ Discord r x δ k) 4 M ∧
      N < 2*D*4*M.length := by
  have call (F) (f : List.Sublist F t) (d : N ≤ 2*D*F.length) :
      ∃ k : List E, k ⊆ F ∧ 0 < k.length ∧ k.length ≤ 4 ∧
        (W k ∧ Discord r x δ k) := by
    obtain ⟨l,z,u,v⟩ := cond F f d
    obtain ⟨k,i,a,b,d⟩ := discord_short v
    exact ⟨k,fun _ m => z (i m),a,b,mono l k i u,d⟩
  obtain ⟨M,m,h⟩ := greedy t nd call
  rw [Nat.mul_assoc 2 D t.length] at h
  exact ⟨M,m,by omega⟩

end Pack
end
end Array101.Hol

#print axioms Array101.Hol.Four.scale
#print axioms Array101.Hol.Patch.hereditary
#print axioms Array101.Hol.extract4
#print axioms Array101.Hol.collect4

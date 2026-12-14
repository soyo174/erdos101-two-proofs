import RectZoom101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

private theorem slope_cmp (T : ℝ → ℝ → Prop)
    (mono : ∀{x y u v}, T x u → T y v → x < y → u ≤ v)
    (f : ℝ → ℝ) (inc : ∀ a b, T (a-b) (f a-f b))
    {x y u v : ℝ} (pu : T x u) (pv : T y v) (nn : 0≤x) (pos : 0<y) :
    u*y ≤ v*x := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (v*y/(u*y-v*x))
  let m := ⌊(n:ℝ)*x/y⌋₊+1
  have mp : 0<(m:ℝ) := by unfold m; positivity
  have vp : 0≤v := by simpa using mono (inc 0 0) pv (by simpa)
  have np : 0<(n:ℝ) := (div_nonneg (mul_nonneg vp pos.le) (sub_nonneg.mpr h.le)).trans_lt hn
  have t : (n:ℝ)*x < (m:ℝ)*y := by
    apply (div_lt_iff₀ pos).mp
    simpa only [m,Nat.cast_succ] using Nat.lt_floor_add_one ((n:ℝ)*x/y)
  obtain ⟨L,lo,hi⟩ := exists_between t
  have a : x < L/n := (lt_div_iff₀ np).mpr (by linarith)
  have b : L/m < y := (div_lt_iff₀ mp).mpr (by linarith)
  have low (k : ℕ) : (k:ℝ)*u ≤ f (k*(L/n))-f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := mono pu (inc ((k+1:ℕ)*(L/n)) (k*(L/n))) (by push_cast;linarith)
      push_cast at *
      linarith
  have high (k : ℕ) : f (k*(L/m))-f 0 ≤ (k:ℝ)*v := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := mono (inc ((k+1:ℕ)*(L/m)) (k*(L/m))) pv (by push_cast;linarith)
      push_cast at *
      linarith
  have e := low n
  have g := high m
  rw [mul_div_cancel₀ _ np.ne'] at e
  rw [mul_div_cancel₀ _ mp.ne'] at g
  have w : (m:ℝ)*y ≤ (n:ℝ)*x+y := by
    have l := (le_div_iff₀ pos).mp (Nat.floor_le
      (show 0 ≤ (n:ℝ)*x/y by positivity))
    unfold m
    push_cast
    linarith
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  linarith only [hn,mul_le_mul_of_nonneg_right (e.trans g) pos.le,mul_le_mul_of_nonneg_right w vp]

private theorem slope_all (T : ℝ → ℝ → Prop)
    (mono : ∀{x y u v}, T x u → T y v → x < y → u ≤ v)
    (f : ℝ → ℝ) (inc : ∀ a b, T (a-b) (f a-f b))
    (neg : ∀{x u}, T x u → T (-x) (-u)) :
    ∃ d : ℝ, 0≤d ∧ ∀ x u, T x u → u=d*x := by
  let d := f 1-f 0
  have t : T 1 d := by simpa only [sub_zero,d] using inc 1 0
  refine ⟨d,by simpa using mono (inc 0 0) t (by norm_num),?_⟩
  have nonneg {x u} (p : T x u) (nn : 0 ≤ x) : u=d*x := by
    have b := slope_cmp T @mono f inc p t nn one_pos
    rcases nn.eq_or_lt with a|a
    · have c := slope_cmp T @mono f inc (neg p) t (by linarith) one_pos
      subst x
      linarith
    have c := slope_cmp T @mono f inc t p zero_le_one a
    linarith
  intro x u p
  rcases le_total 0 x with a|a
  · exact nonneg p a
  linarith [nonneg (neg p) (neg_nonneg.mpr a)]

/-- A relation preserving three independent foliations is a linear homothety,
even with zero jumps and with no regularity of the selected representatives. -/
private theorem triple_order (E : Pt → Pt → Prop)
    (all : ∀ x, ∃ u, E x u) (base : E 0 0)
    (hi : ∀ x y u v, E x u → E y v → x.1+x.2<y.1+y.2 → u.1+u.2≤v.1+v.2)
    (step : ∀ ε : ℝ, 0<ε → ∃ a : Pt, |a.1|≤ε ∧ |a.2|≤ε ∧
      ∀ x y u v, E x u → E y v → (y.1=x.1+a.1 → u.1≤v.1) ∧ (y.2=x.2+a.2 → u.2≤v.2)) :
    ∃ d : ℝ, 0≤d ∧ ∀ x u, E x u → u=d • x := by
  let P (t d : ℝ) := ∃ x y u v, E x u ∧ E y v ∧ t=y.1-x.1 ∧ d=v.1-u.1
  let Q (t d : ℝ) := ∃ x y u v, E x u ∧ E y v ∧ t=y.2-x.2 ∧ d=v.2-u.2
  have a (t : ℝ) : ∃ d, P t d := by
    obtain ⟨v,ev⟩ := all (t,0)
    exact ⟨_,_,_,_,_,base,ev,(sub_zero _).symm,rfl⟩
  have b (t : ℝ) : ∃ d, Q t d := by
    obtain ⟨v,ev⟩ := all (0,t)
    exact ⟨_,_,_,_,_,base,ev,(sub_zero _).symm,rfl⟩
  have pneg {t d} (p : P t d) : P (-t) (-d) := by
    obtain ⟨x,y,u,v,hx,hy,rfl,rfl⟩ := p
    exact ⟨_,_,_,_,hy,hx,neg_sub ..,neg_sub ..⟩
  have qneg {t d} (p : Q t d) : Q (-t) (-d) := by
    obtain ⟨x,y,u,v,hx,hy,rfl,rfl⟩ := p
    exact ⟨_,_,_,_,hy,hx,neg_sub ..,neg_sub ..⟩
  have between {t z d g} (p : P t d) (q : Q z g) (l : t < z) : d ≤ g := by
    obtain ⟨x,y,u,v,hx,hy,rfl,rfl⟩ := p
    obtain ⟨i,j,w,r,hi',hj,rfl,rfl⟩ := q
    obtain ⟨k,h₁,h₂,s⟩ := step ((j.2-i.2-(y.1-x.1))/8) (by linarith)
    obtain ⟨B,hB⟩ := all (y.1+k.1,i.2+k.2)
    obtain ⟨C,hC⟩ := all (x.1-k.1,j.2-k.2)
    have l1 := (s _ _ _ _ hy hB).1 rfl
    have l2 := (s _ _ _ _ hi' hB).2 rfl
    have l3 := (s _ _ _ _ hC hx).1 (sub_add_cancel ..).symm
    have l4 := (s _ _ _ _ hC hj).2 (sub_add_cancel ..).symm
    have l5 := hi _ _ _ _ hB hC (by dsimp;linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2])
    linarith
  have back {t z d g} (p : Q t d) (q : P z g) (l : t < z) : d ≤ g :=
    neg_le_neg_iff.mp (between (pneg q) (qneg p) (neg_lt_neg l))
  let T := fun t d => P t d ∨ Q t d
  have order {x y u v} (s : T x u) (r : T y v) (l : x<y) : u ≤ v := by
    obtain ⟨m,h,g⟩ := exists_between l
    obtain ⟨_,p⟩ := a m
    obtain ⟨_,q⟩ := b m
    rcases s with s|s <;> rcases r with r|r
    · exact (between s q h).trans (back q r g)
    · exact between s r l
    · exact back s r l
    · exact (back s p h).trans (between p r g)
  choose φ hφ using fun t : ℝ => all (t,0)
  obtain ⟨d,dp,h⟩ := slope_all T @order (fun t => (φ t).1)
    (fun x y => Or.inl ⟨_,_,_,_,hφ y,hφ x,rfl,rfl⟩)
    (fun s => Or.imp pneg qneg s)
  refine ⟨d,dp,?_⟩
  intro x u e
  have l := h _ _ (.inl ⟨_,_,_,_,base,e,rfl,rfl⟩)
  have j := h _ _ (.inr ⟨_,_,_,_,base,e,rfl,rfl⟩)
  exact Prod.ext (by simpa using l) (by simpa using j)

namespace Guides
variable {Φ : Pt → Pt} {w o : Pt} (G : Guides Φ w o)
  (F : Ultrafilter ℝ) (le : (F : Filter ℝ) ≤ 𝓝[>] 0)

def hit (le : (F : Filter ℝ) ≤ 𝓝[>] 0) (x y : Pt) :=
  ∃ p : ℝ → Pt, Trace Φ w F p (G.H.symm x) ∧
    BoundsAt o (G.lens F le).s F p (G.J.symm y)

theorem hit_all (x : Pt) : ∃ y, G.hit F le x y := by
  obtain ⟨p,t⟩ := (G.lens F le).onto (G.H.symm x)
  obtain ⟨z,l⟩ := G.all_land F le t
  exact ⟨G.J z,p,t,by rwa [G.J.symm_apply_apply]⟩

private theorem shift {x y u v a b : ℝ} (ha : a≠0) (hb : b≠0)
    (f : x<y → u≤v) (g : y<x → v≤u) {ε : ℝ} (ep : 0<ε)
    (e : a*y=a*x+(if 0 < a*b then ε else -ε)) :
    b*u≤b*v := by
  rcases lt_or_gt_of_ne ha with a'|a' <;> rcases lt_or_gt_of_ne hb with b'|b'
  · rw [if_pos (mul_pos_of_neg_of_neg a' b')] at e
    exact mul_le_mul_of_nonpos_left (g (by nlinarith)) b'.le
  · rw [if_neg (mul_neg_of_neg_of_pos a' b').not_gt] at e
    exact mul_le_mul_of_nonneg_left (f (by nlinarith)) b'.le
  · rw [if_neg (mul_neg_of_pos_of_neg a' b').not_gt] at e
    exact mul_le_mul_of_nonpos_left (g (by nlinarith)) b'.le
  rw [if_pos (mul_pos a' b')] at e
  exact mul_le_mul_of_nonneg_left (f (by nlinarith)) b'.le

theorem output :
    ∃ d : ℝ, 0≤d ∧ ∀ x u, G.hit F le x u → u=d • x := by
  apply triple_order _ (G.hit_all F le)
  · refine ⟨fun _ => o,?_,?_⟩
    · simp [Trace,G.base]
    simp [BoundsAt]
  · rintro x y u v ⟨p,t,hp⟩ ⟨q,s,hq⟩ h
    have l := Compares.lim G.third le (G.lens F le).pos t s hp hq
      (by rw [←G.hsum,←G.hsum,G.H.apply_symm_apply,G.H.apply_symm_apply]; exact h)
    rw [←G.jsum,←G.jsum,G.J.apply_symm_apply,G.J.apply_symm_apply] at l
    exact l
  intro ε ep
  refine ⟨(if 0<G.a*G.c then ε else -ε, if 0<G.b*G.d then ε else -ε),?_,?_,?_⟩
  · dsimp only;split <;> simp [abs_of_pos ep]
  · dsimp only;split <;> simp [abs_of_pos ep]
  rintro x y u v ⟨p,t,hp⟩ ⟨q,s,hq⟩
  have a (z) : G.a*wedge G.v (G.H.symm z)=z.1 := by rw [←G.hf,G.H.apply_symm_apply]
  have b (z) : G.b*wedge G.u (G.H.symm z)=z.2 := by rw [←G.hs,G.H.apply_symm_apply]
  have c (z) : G.c*test G.x (G.J.symm z)=z.1 := by rw [←G.jf,G.J.apply_symm_apply]
  have d (z) : G.d*test G.y (G.J.symm z)=z.2 := by rw [←G.js,G.J.apply_symm_apply]
  constructor
  · intro e
    rw [←c u,←c v]
    exact shift G.an G.cn (Compares.lim G.first le (G.lens F le).pos t s hp hq)
      (Compares.lim G.first le (G.lens F le).pos s t hq hp) ep (by rw [a,a];exact e)
  intro e
  rw [←d u,←d v]
  exact shift G.bn G.dn (Compares.lim G.second le (G.lens F le).pos t s hp hq)
    (Compares.lim G.second le (G.lens F le).pos s t hq hp) ep (by rw [b,b];exact e)

def M := G.H.trans G.J.symm

theorem scaled :
    ∃ d : ℝ, 0≤d ∧ ∀ (p : ℝ → Pt) (x : Pt), Trace Φ w F p x →
      BoundsAt o (G.lens F le).s F p (d • G.M x) := by
  obtain ⟨d,dp,s⟩ := G.output F le
  refine ⟨d,dp,?_⟩
  intro p x h
  obtain ⟨z,t⟩ := G.all_land F le h
  have e := s (G.H x) (G.J z) ⟨p,by rwa [G.H.symm_apply_apply],by rwa [G.J.symm_apply_apply]⟩
  have k : z=d • G.M x := by
    rw [←G.J.symm_apply_apply z,e,map_smul]
    rfl
  rwa [←k]
end Guides
end
end Rect101.Shift.Cut.Sight.Cloud

import EntryGeoCore101
/- CapGridData101 -/
section
namespace CapGridData101
open Filter Classical
noncomputable section
open CapImplicit101
variable {ι : Type}
/-- The two curved roles are X and Z. P is the remaining role and m the slope.
Each bound counts different real coordinates, not incidences. -/
structure Input (D J n : ℕ) (E : Finset ι) (X Z P m : ι → ℝ) (Y : ℝ → ℝ) : Prop where
  dense : n^2 ≤ J*E.card
  nx : (E.image X).card ≤ n
  nz : (E.image Z).card ≤ n
  np : (E.image P).card ≤ n
  xz : Set.InjOn (fun i => (X i,Z i)) (E : Set ι)
  xp : Set.InjOn (fun i => (X i,P i)) (E : Set ι)
  zp : Set.InjOn (fun i => (Z i,P i)) (E : Set ι)
  mp : Set.InjOn (fun i => (m i,P i)) (E : Set ι)
  mz : Set.InjOn (fun i => (m i,Z i)) (E : Set ι)
  dx : ∀ i∈E, X i ≠ P i
  dz : ∀ i∈E, Z i ≠ P i
  vx : ∀ i∈E, m i*(X i-P i)=Y (X i)-Y (P i)
  vz : ∀ i∈E, m i*(Z i-P i)=Y (Z i)-Y (P i)
  fx : ∃ f : Poly, f≠0 ∧ f.totalDegree≤D ∧ ∀i∈E, ev f (X i) (Y (X i))=0
  fz : ∃ f : Poly, f≠0 ∧ f.totalDegree≤D ∧ ∀i∈E, ev f (Z i) (Y (Z i))=0
def Path (E : Finset ι) (Z : ι → ℝ) (r:ι×ι) :=
  r.1∈E ∧ r.2∈E ∧ r.1≠r.2 ∧ Z r.1=Z r.2
structure Output (L b K n : ℕ) (E : Finset ι) (X Z P : ι → ℝ)
    (R : Finset (ι×ι)) (U V : ℝ → Finset ℝ) (B : (ι×ι) → Fin L → ι×ι) : Prop where
  dense : n^3 ≤ K*R.card
  sizeU : ∀x,(U x).card≤b
  sizeV : ∀z,(V z).card≤b
  symU : ∀{x y}, y∈U x → x∈U y
  symV : ∀{z y}, y∈V z → z∈V y
  base : ∀r∈R, Path E Z r
  valid : ∀r∈R,∀ i, Path E Z (B r i)
  centers : ∀r∈R,∀ i, P (B r i).1=P r.1 ∧ P (B r i).2=P r.2
  near : ∀r∈R,∀ i, X (B r i).1∈U (X r.1) ∧ X (B r i).2∈U (X r.2) ∧
    Z (B r i).1∈V (Z r.1)
  distinct : ∀r∈R, Function.Injective (fun i => Z (B r i).1)
def Grid (D J L:ℕ) :=
  ∃ b K N:ℕ,0<b ∧ 0<K ∧ 0<N ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P m:ι→ℝ}
    {Y:ℝ→ℝ}, N≤n → Input D J n E X Z P m Y →
    ∃ R U V B, Output L b K n E X Z P R U V B
theorem Output.path {L b K n:ℕ} {E:Finset ι} {X Z P:ι→ℝ} {R U V B}
    (h : Output L b K n E X Z P R U V B) {r} (hr:r∈R) : Path E Z r :=
  h.base r hr
end
end CapGridData101
end

/- CapGridPoly101 -/
section
namespace CapGridPoly101
open Filter Classical
noncomputable section
open CapImplicit101 MvPolynomial
variable {f:Poly} {D:ℕ} {x y:ℝ}
theorem vanish (h : ∀x y, ev f x y=0) : f=0 := by
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  have e : atXY (z false) (z true)=z := by funext j;cases j <;> rfl
  simpa only [ev,e] using h (z false) (z true)
theorem powers (hd:f.totalDegree≤D) {s:Bool→₀ℕ} (hs:s∈f.support) :
    s true + s false ≤ D := by
  have hh := (le_totalDegree hs).trans hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at hh
theorem lower (hd:f.totalDegree≤D) (j:Bool) :
    (pderiv j f).totalDegree≤D-1 := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases h:s j=0
  · simp [h]
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool]
  have := powers hd hs
  cases j <;> simp <;> omega
theorem pointwise (f:Poly) (A B:Polynomial ℝ) :
    let q := eval₂Hom Polynomial.C (atXY A B) f
    ∀ t, q.eval t=ev f (A.eval t) (B.eval t) := by
  dsimp only
  intro t
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q h k => simp only [ev,map_add,Polynomial.eval_add] at *;rw [h,k]
  | mul_X p i h =>
    simp only [ev,map_mul,Polynomial.eval_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> rfl
theorem bound (hd:f.totalDegree≤D) (A B:Polynomial ℝ) (ha:A.natDegree≤1)
    (hb:B.natDegree≤1) : (eval₂Hom Polynomial.C (atXY A B) f).natDegree≤D := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact (Nat.add_le_add (by simpa [atXY] using Nat.mul_le_mul_left (s true) hb)
    (by simpa [atXY] using Nat.mul_le_mul_left (s false) ha)).trans (powers hd hs)
def Slice (h : ℝ→ℝ) (D:ℕ) := ∃p : Polynomial ℝ,p.natDegree≤D ∧ ∀x,p.eval x=h x
theorem vertical (hd:f.totalDegree≤D) (x:ℝ) : Slice (ev f x) D := by
  refine ⟨_,bound hd (Polynomial.C x) Polynomial.X (by simp) (by simp),fun y => ?_⟩
  rw [pointwise,Polynomial.eval_C,Polynomial.eval_X]
theorem horizontal (hd:f.totalDegree≤D) (y:ℝ) : Slice (fun x => ev f x y) D := by
  refine ⟨_,bound hd Polynomial.X (Polynomial.C y) (by simp) (by simp),fun x => ?_⟩
  rw [pointwise,Polynomial.eval_X,Polynomial.eval_C]
theorem zeroes {h:ℝ→ℝ} (hs:Slice h D) (hn:∃t,h t≠0) :
    ∃s:Finset ℝ,s.card≤D ∧ ∀t,h t=0 → t∈s := by
  obtain ⟨p,hp,he⟩ := hs
  obtain ⟨t,ht⟩ := hn
  have nz : p≠0 := fun hz => ht (by rw [←he,hz,Polynomial.eval_zero])
  exact ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp),
    fun x hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ((he x).trans hx))⟩
theorem continuousX (f:Poly) (y:ℝ) : Continuous (fun x => ev f x y) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev];exact continuous_const
  | add p q h k => simp only [ev,map_add] at *;exact h.add k
  | mul_X p i h =>
    simp only [ev,map_mul,eval_X] at *
    apply h.mul
    cases i
    · exact continuous_id
    exact continuous_const
theorem derivative (f:Poly) (x y:ℝ) :
    HasDerivAt (fun t => ev f x t) (ev (pderiv true f) x y) y := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [ev,pderiv_C,map_zero,eval_C]
    exact hasDerivAt_const _ _
  | add p q h k =>
    simpa only [ev,map_add] using h.fun_add k
  | mul_X p i h =>
    have hy : HasDerivAt (fun u => ev (X i) x u) (ev (pderiv true (X i)) x y) y := by
      cases i
      · simp only [ev,eval_X,pderiv_X_of_ne (by decide : false≠true),map_zero]
        exact hasDerivAt_const _ _
      simp only [ev,eval_X,pderiv_X_self,map_one]
      exact hasDerivAt_id _
    simpa only [ev,pderiv_mul,map_mul,map_add] using h.fun_mul hy
def shift (p q:ℝ) (f:Poly) :=
  eval₂Hom C (atXY (X false) (C q + X true*(X false-C p))) f
theorem shifted (p q:ℝ) (f:Poly) (x m:ℝ) :
    ev (shift p q f) x m = ev f x (q+m*(x-p)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev,shift]
  | add f g h k => simp only [ev,shift,map_add] at *;rw [h,k]
  | mul_X f i h =>
    simp only [ev,shift,map_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> simp [atXY]
theorem shift_nz (p q:ℝ) (h:f≠0) : shift p q f ≠0 := by
  intro bad
  apply h
  apply vanish
  intro x y
  apply congrFun (g:=fun _ : ℝ => (0:ℝ))
    (Continuous.ext_on (dense_compl_singleton p) (continuousX f y) continuous_const ?_) x
  intro t ht
  have ne : t≠p := ht
  have eq := shifted p q f t ((y-q)/(t-p))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne),add_sub_cancel,bad] at eq
  change ev f t y=0
  rw [←eq]
  exact map_zero _
theorem shift_degree (p q:ℝ) (hd:f.totalDegree≤D) : (shift p q f).totalDegree ≤ 2*D := by
  have hq : (C q + X true*(X false-C p)).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    apply (totalDegree_mul _ _).trans
    have hh := totalDegree_sub (X false) (C p)
    simp only [totalDegree_X,totalDegree_C] at *
    omega
  unfold shift
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans
  simp [atXY,totalDegree_X]
  have h' := Nat.mul_le_mul_left (s true) hq
  have := powers hd hs
  omega
theorem continuousY (f:Poly) (x:ℝ) : Continuous (ev f x) :=
  continuous_iff_continuousAt.mpr fun y => (derivative f x y).continuousAt
theorem flat (h:pderiv true f=0) (x a b:ℝ) : ev f x a=ev f x b := by
  apply is_const_of_deriv_eq_zero (f:=ev f x) (fun y => (derivative f x y).differentiableAt)
  intro y
  rw [(derivative f x y).deriv,h]
  exact map_zero _
theorem interval {a b z:ℝ} (hz:z∈Set.Icc a b) (hr:ev f x z=0) :
    0∈Set.uIcc (ev f x a) (ev f x b) ∨ ∃c∈Set.Icc a b,ev (pderiv true f) x c=0 := by
  by_cases ha : ev f x a=0
  · exact .inl (ha ▸ Set.left_mem_uIcc)
  by_cases hb : ev f x b=0
  · exact .inl (hb ▸ Set.right_mem_uIcc)
  have ax : a<z := lt_of_le_of_ne hz.1 (by rintro rfl;exact ha hr)
  have xb : z<b := lt_of_le_of_ne hz.2 (by rintro rfl;exact hb hr)
  let h := ev f x
  have cont := continuousY f x
  have rol (u v:ℝ) (hu:a≤u) (hv:v≤b) (huv:u<v) (he:h u=h v) :
      ∃c∈Set.Icc a b,ev (pderiv true f) x c=0 := by
    obtain ⟨c,hc,he'⟩ := exists_hasDerivAt_eq_zero (f':=ev (pderiv true f) x) huv
      cont.continuousOn he (fun t _ => derivative f x t)
    exact ⟨c,⟨hu.trans hc.1.le,hc.2.le.trans hv⟩,he'⟩
  have alt : 0∈Set.uIcc (h a) (h b) ∨ h a∈Set.uIcc (h z) (h b) ∨
      h b∈Set.uIcc (h a) (h z) := by
    simp only [h,Set.mem_uIcc,hr]
    grind
  rcases alt with ht|ht|ht
  · exact .inl ht
  · obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=h) cont.continuousOn ht
    rw [Set.uIcc_of_le xb.le] at ht
    exact .inr (rol a t le_rfl ht.2 (ax.trans_le ht.1) he.symm)
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=h) cont.continuousOn ht
  rw [Set.uIcc_of_le ax.le] at ht
  exact .inr (rol t b ht.1 le_rfl (ht.2.trans_lt xb) he)
theorem rectangle {a b c d:ℝ} (hx:x∈Set.Icc a b) (hy:y∈Set.Icc c d) (hr:ev f x y=0) :
    (∃t∈Set.Icc a b,ev f t c=0) ∨ (∃t∈Set.Icc a b,ev f t d=0) ∨
    (∃t∈Set.Icc c d,ev f a t=0) ∨
    (∃u∈Set.Icc a b,∃t∈Set.Icc c d,ev (pderiv true f) u t=0) := by
  rcases interval hy hr with h|⟨t,ht,e⟩
  · have alt : 0∈Set.uIcc (ev f a c) (ev f x c) ∨ 0∈Set.uIcc (ev f a d) (ev f x d) ∨
        0∈Set.uIcc (ev f a c) (ev f a d) := by
      simp only [Set.mem_uIcc] at h ⊢
      grind
    have aux (z:ℝ) (h:0∈Set.uIcc (ev f a z) (ev f x z)) : ∃t∈Set.Icc a b,ev f t z=0 := by
      obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (continuousX f z).continuousOn h
      rw [Set.uIcc_of_le hx.1] at ht
      exact ⟨t,⟨ht.1,ht.2.trans hx.2⟩,he⟩
    rcases alt with h'|h'|h'
    · exact .inl (aux _ h')
    · exact .inr (.inl (aux _ h'))
    obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (continuousY f a).continuousOn h'
    rw [Set.uIcc_of_le (hy.1.trans hy.2)] at ht
    exact .inr (.inr (.inl ⟨t,ht,he⟩))
  exact .inr (.inr (.inr ⟨x,hx,t,ht,e⟩))
end
end CapGridPoly101
end

/- CapGridCount101 -/
section
namespace CapGridCount101
open Filter Classical
noncomputable section
open Finset CapGridPoly101 CapImplicit101
variable {α β ι : Type} {m n d : ℕ} {S : Finset α} {T : Finset β}
def group (S:Finset α) (k:α→β) (a:β) := S.filter fun x => k x=a
@[simp] theorem in_group {k:α→β} {a:β} {x:α} : x∈group S k a ↔ x∈S ∧ k x=a :=
  Finset.mem_filter
theorem size (k:α→β) (hk:∀x∈S,k x∈T) (h:∀y∈T,(group S k y).card≤ m) :
    S.card≤ m*T.card :=
  card_le_mul_card_image_of_maps_to hk m h
structure Axis where
  s : Finset ℕ
  l : ℕ→ℝ
  r : ℕ→ℝ
  valid : ∀i∈s,l i≤r i
  separate : ∀i∈s,∀j∈s,∀x:ℝ,x∈Set.Icc (l i) (r i) → x∈Set.Icc (l j) (r j) → i=j
def box (A:Axis) (i:ℕ) := Set.Icc (A.l i) (A.r i)
def hits (A B:Axis) (f:Poly) :=
  (A.s ×ˢ B.s).filter fun p => ∃x∈box A p.1,∃y∈box B p.2,ev f x y=0
theorem cover (A:Axis) (S:Finset ι) (i:ι→ℕ) (h:∀a∈S,i a∈A.s)
    (sep:Set.InjOn i S) {R:Finset ℝ}
    (w:∀a∈S,∃x∈R,x∈box A (i a)) : S.card≤R.card := by
  have aux (a:ι) : ∃x:ℝ,a∉S ∨ x∈R ∧ x∈box A (i a) := by
    by_cases ha:a∈S
    · obtain ⟨x,hx,hb⟩ := w a ha
      exact ⟨x,Or.inr ⟨hx,hb⟩⟩
    exact ⟨0,Or.inl ha⟩
  choose f spec using aux; have hf := fun a (ha : a∈S) => (spec a).resolve_left (fun hn => hn ha)
  refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb e
  exact sep ha hb (A.separate _ (h a ha) _ (h b hb) (f b) (e ▸ (hf a ha).2) (hf b hb).2)
theorem border (A B:Axis) {D M:ℕ} (ha:A.s.card≤M) (hb:B.s.card≤M) (u:ℕ→ℝ)
    (hu:∀i∈A.s,u i∈box A i) (H:ℝ→ℝ→ℝ)
    (hv:∀x,Slice (H x) D) (hh:∀y,Slice (fun x => H x y) D)
    (nz:∃x y,H x y≠0) (S:Finset ι) (i j:ι→ℕ)
    (hi:∀a∈S,i a∈A.s) (hj:∀a∈S,j a∈B.s)
    (sep:Set.InjOn (fun a => (i a,j a)) S)
    (hit:∀a∈S,∃y∈box B (j a), H (u (i a)) y=0) : S.card≤2*D*M := by
  obtain ⟨x,y,hxy⟩ := nz
  obtain ⟨R,hR,root⟩ := zeroes (hh y) ⟨x,hxy⟩
  let F := A.s.filter fun a => H (u a) y=0
  have few : F.card≤D := by
    apply le_trans _ hR
    apply cover A F id (fun _ ha => (mem_filter.mp ha).1) (Set.injOn_id _)
    intro a h
    exact ⟨u a,root _ (mem_filter.mp h).2,hu _ (mem_filter.mp h).1⟩
  let U := S.filter fun a => H (u (i a)) y=0
  let V := S.filter fun a => ¬H (u (i a)) y=0
  have small : U.card≤D*M := by
    apply le_trans _ (Nat.mul_le_mul few hb)
    rw [←card_product]
    apply card_le_card_of_injOn (fun a => (i a,j a)) _ (sep.mono (filter_subset _ _))
    intro a h
    obtain ⟨ma,eq⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi a ma,eq⟩,hj a ma⟩
  have other : V.card≤D*M := by
    apply le_trans _ (Nat.mul_le_mul_left _ ha)
    apply size i (fun a h => hi a (mem_filter.mp h).1)
    intro k _
    let W := group V i k
    by_cases hn : W.Nonempty
    · obtain ⟨a,ma⟩ := hn
      have e := in_group.mp ma
      have non : H (u k) y≠0 := e.2 ▸ (mem_filter.mp e.1).2
      obtain ⟨R',h',root'⟩ := zeroes (hv (u k)) ⟨y,non⟩
      have mem (b) (hm:b∈W) : b∈S := (mem_filter.mp (in_group.mp hm).1).1
      apply le_trans _ h'
      apply cover B W j (fun b hw => hj b (mem b hw))
      · intro b mb c mc he
        exact sep (mem b mb) (mem c mc) (Prod.ext
          ((in_group.mp mb).2.trans (in_group.mp mc).2.symm) he)
      intro b hm
      obtain ⟨z,hz,eq⟩ := hit b (mem b hm)
      rw [(in_group.mp hm).2] at eq
      exact ⟨z,root' _ eq,hz⟩
    exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le.trans (Nat.zero_le _)
  have sum : U.card+V.card=S.card := card_filter_add_card_filter_not _
  rw [Nat.mul_assoc];omega
open MvPolynomial
def factor (D:ℕ) := 6*(D+1)^2
theorem poly (A B:Axis) {D M:ℕ} (ha:A.s.card≤M) (hb:B.s.card≤M)
    {f:Poly} (hd:f.totalDegree≤D) (hn:f≠0) : (hits A B f).card≤factor D*M := by
  induction D using Nat.strong_induction_on generalizing f with
  | h D ih =>
    let E := A.s ×ˢ B.s
    let V := E.filter fun p => ∃y∈box B p.2,ev f (A.l p.1) y=0
    let H (u:ℕ→ℝ) := E.filter fun p => ∃x∈box A p.1,ev f x (u p.2)=0
    have nz : ∃x y,ev f x y≠0 := by by_contra! h;exact hn (vanish h)
    have hv : V.card≤2*D*M := by
      apply border A B ha hb A.l (fun i hi => ⟨le_rfl,A.valid i hi⟩)
        (ev f) (vertical hd) (horizontal hd) nz V Prod.fst Prod.snd
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).2
      · exact Set.injOn_id _
      exact fun _ h => (mem_filter.mp h).2
    have hh (u:ℕ→ℝ) (hu:∀i∈B.s,u i∈box B i) : (H u).card≤2*D*M := by
      have nz' : ∃y x,ev f x y≠0 := by rwa [exists_comm]
      apply border B A hb ha u hu (fun y x => ev f x y)
        (horizontal hd) (vertical hd) nz' (H u) Prod.snd Prod.fst
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).2
      · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
      · exact fun _ _ _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
      exact fun _ h => (mem_filter.mp h).2
    have h₁ := hh B.l fun i hi => ⟨le_rfl,B.valid i hi⟩
    have h₂ := hh B.r fun i hi => ⟨B.valid i hi,le_rfl⟩
    by_cases h : pderiv true f=0
    · have sub : hits A B f ⊆ H B.l := by
        intro p hp
        obtain ⟨pE,x,hx,y,_,hr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨pE,x,hx,(flat h x _ y).trans hr⟩
      apply ((card_le_card sub).trans h₁).trans
      apply Nat.mul_le_mul_right
      unfold factor
      nlinarith
    have pos : 0<D := by
      by_contra! hz
      have h0 := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hd.trans hz))
      exact h (by rw [h0,pderiv_C])
    let T := hits A B (pderiv true f)
    have prior : T.card≤factor (D-1)*M := ih _ (by omega) (lower hd _) h
    have sub : hits A B f ⊆ H B.l ∪ (H B.r ∪ (V ∪ T)) := by
      intro p hp
      obtain ⟨pE,x,hx,y,hy,hr⟩ := mem_filter.mp hp
      simp only [mem_union]
      rcases rectangle hx hy hr with h|h|h|h
      · exact .inl (mem_filter.mpr ⟨pE,h⟩)
      · exact .inr (.inl (mem_filter.mpr ⟨pE,h⟩))
      · exact .inr (.inr (.inl (mem_filter.mpr ⟨pE,h⟩)))
      exact .inr (.inr (.inr (mem_filter.mpr ⟨pE,h⟩)))
    have h₃ := card_union_le V T
    have h₄ := card_union_le (H B.r) (V∪T)
    have h₅ := (card_le_card sub).trans (card_union_le _ _)
    have h₆ : (2*D*M)+(2*D*M)+(2*D*M)+factor (D-1)*M ≤ factor D*M := by
      rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      unfold factor
      rw [Nat.sub_add_cancel pos]
      nlinarith
    omega
end
end CapGridCount101
end

/- CapGridBins101 -/
section
namespace CapGridBins101
open Filter Classical
noncomputable section
open Finset CapGridCount101 CapGridPoly101 CapImplicit101
variable {S:Finset ℝ} {m n:ℕ}
def rank (S:Finset ℝ) (x:ℝ) := (S.filter (· < x)).card
def key (S:Finset ℝ) (m:ℕ) (x:ℝ) := rank S x/m
theorem strict {x y:ℝ} (hx:x∈S) (hy:x<y) : rank S x<rank S y := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨a,b.trans hy⟩
  intro h
  exact (lt_irrefl x) (mem_filter.mp (h (mem_filter.mpr ⟨hx,hy⟩))).2
theorem inj (S:Finset ℝ) : Set.InjOn (rank S) S := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact ((strict hx h).ne he).elim
  · exact h
  exact ((strict hy h).ne he.symm).elim
theorem capacity (S:Finset ℝ) (hm:0< m) (i:ℕ) :
    (group S (key S m) i).card≤ m := by
  have h : (group S (key S m) i).card≤(Ico (i*m) ((i+1)*m)).card := by
    apply card_le_card_of_injOn (rank S)
    · intro x hx
      have he : rank S x/m=i := (in_group.mp hx).2
      apply mem_Ico.mpr
      exact ⟨(Nat.le_div_iff_mul_le hm).mp he.ge,(Nat.div_lt_iff_lt_mul hm).mp (by omega)⟩
    exact fun a ha b hb => inj S (in_group.mp ha).1 (in_group.mp hb).1
  rwa [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left] at h
theorem width (S:Finset ℝ) (m:ℕ) : (S.image (key S m)).card≤S.card/m+1 := by
  have h : S.image (key S m)⊆range (S.card/m+1) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _)))
  simpa using card_le_card h
theorem precedes {x y:ℝ} (_hx:x∈S) (hy:y∈S) (h:key S m x<key S m y) : x<y := by
  by_contra! e
  apply h.not_ge
  apply Nat.div_le_div_right
  rcases e.eq_or_lt with he|he
  · rw [he]
  exact (strict hy he).le
theorem axis (S:Finset ℝ) (m:ℕ) :
    ∃ A:Axis, A.s.card≤S.card/m+1 ∧ ∀x∈S, key S m x∈A.s ∧ x∈box A (key S m x) := by
  let f := key S m
  let J := S.image f
  have endpoints (i:ℕ) : ∃l r:ℝ, i∈J → l∈S ∧ r∈S ∧ f l=i ∧ f r=i ∧ l≤r ∧
      ∀x∈S,f x=i → x∈Set.Icc l r := by
    by_cases h:i∈J
    · obtain ⟨x,hx,he⟩ := mem_image.mp h
      let T := group S f i
      have ne:T.Nonempty := ⟨x,in_group.mpr ⟨hx,he⟩⟩
      have l := in_group.mp (T.min'_mem ne)
      have r := in_group.mp (T.max'_mem ne)
      exact ⟨_,_,fun _ => ⟨l.1,r.1,l.2,r.2,T.min'_le _ (T.max'_mem ne),
        fun y hy h' => ⟨T.min'_le _ (in_group.mpr ⟨hy,h'⟩),T.le_max' _ (in_group.mpr ⟨hy,h'⟩)⟩⟩⟩
    exact ⟨0,0,fun hi => (h hi).elim⟩
  choose l r H using endpoints
  have sep (i) (hi:i∈J) (j) (hj:j∈J) (h:i<j) : r i<l j := by
    obtain ⟨_,ri,_,hr,_⟩ := H i hi
    obtain ⟨lj,_,hl,_⟩ := H j hj
    apply precedes (m:=m) ri lj
    change f (r i)<f (l j)
    rwa [hr,hl]
  have ne (i) (hi:i∈J) (j) (hj:j∈J) (x:ℝ) (hx:x∈Set.Icc (l i) (r i))
      (hy:x∈Set.Icc (l j) (r j)) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((sep i hi j hj h).not_ge (hy.1.trans hx.2)).elim
    · exact h
    exact ((sep j hj i hi h).not_ge (hx.1.trans hy.2)).elim
  refine ⟨⟨J,l,r,fun i hi => (H i hi).2.2.2.2.1,ne⟩,width S m,?_⟩
  intro x hx
  have hi : f x∈J := mem_image_of_mem f hx
  exact ⟨hi,(H _ hi).2.2.2.2.2 x hx rfl⟩
theorem grid {ι:Type} {E:Finset ι} {X Y:ι→ℝ} {T:Finset ℝ}
    (hs:S.card≤n) (ht:T.card≤n) (hx:∀i∈E,X i∈S) (hy:∀i∈E,Y i∈T)
    (m:ℕ) {f:Poly} {D:ℕ} (hd:f.totalDegree≤D) (hn:f≠0)
    (he:∀i∈E, ev f (X i) (Y i)=0) :
    (E.image fun i => (key S m (X i),key T m (Y i))).card ≤ factor D*(n/m+1) := by
  obtain ⟨A,ha,a⟩ := axis S m
  obtain ⟨B,hb,b⟩ := axis T m
  apply le_trans _ (poly A B (ha.trans (Nat.add_le_add_right (Nat.div_le_div_right hs) _))
    (hb.trans (Nat.add_le_add_right (Nat.div_le_div_right ht) _)) hd hn)
  apply card_le_card
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨ma,ax⟩ := a _ (hx i hi)
  obtain ⟨mb,by'⟩ := b _ (hy i hi)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,_,ax,_,by',he i hi⟩
def link (S:Finset ℝ) (m:ℕ) (x:ℝ) :=
  if x∈S then group S (key S m) (key S m x) else ∅
theorem link_size (S:Finset ℝ) (hm:0< m) (x:ℝ) : (link S m x).card≤ m := by
  unfold link;split
  · exact capacity _ hm _
  simp
theorem linked {x y:ℝ} : y∈link S m x ↔ x∈S ∧ y∈S ∧ key S m y=key S m x := by
  unfold link;split <;> simp_all
theorem symmetric {x y:ℝ} (h:y∈link S m x) : x∈link S m y := by
  obtain ⟨a,b,c⟩ := linked.mp h
  exact linked.mpr ⟨b,a,c.symm⟩
end
end CapGridBins101
end

/- CapGridTrim101 -/
section
namespace CapGridTrim101
open Filter Classical
noncomputable section
open Finset CapGridBins101 CapGridCount101 CapGridData101 CapGridPoly101
variable {ι α β:Type} {E:Finset ι} {S T:Finset ℝ} {n m W t D J :ℕ} {X Z P a:ι→ℝ} {Y:ℝ→ℝ}
def hood [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (i:α) := (group E u i).image v
def next [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) (i:α) :=
  if (hood E u v i).card≤t then hood E u v i else ∅
theorem next_size [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) (i:α) :
    (next E u v t i).card≤t := by
  unfold next;split <;> simp_all
def miss [DecidableEq β] (E:Finset ι) (u:ι→α) (v:ι→β) (t:ℕ) :=
  E.filter fun j => v j ∉ next E u v t (u j)
theorem sumgroup (U:Finset α) (P:Finset ι) (k:ι→α) :
    ∑i∈U,(group P k i).card≤P.card := by
  unfold group
  rw [sum_card_fiberwise_eq_card_filter P U k]
  exact card_filter_le _ _
theorem trim [DecidableEq α] [DecidableEq β] {u:ι→α} {v:ι→β} (bins:∀i,(group E u i).card≤ m)
    (bound:(E.image fun a => (u a,v a)).card≤W) (t:ℕ) :
    t*(miss E u v t).card≤W*m := by
  let B := miss E u v t
  let U := B.image u
  let P := E.image fun a => (u a,v a)
  have hv : B.card≤ m*U.card := by
    apply size u (fun x hx => mem_image_of_mem u hx)
    intro y _
    apply le_trans _ (bins y)
    apply card_le_card
    intro i hi
    obtain ⟨ma,e⟩ := in_group.mp hi
    exact in_group.mpr ⟨(mem_filter.mp ma).1,e⟩
  have deg (i:α) (hi:i∈U) : t≤(group P Prod.fst i).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨mj,no⟩ := mem_filter.mp hj
    have large : t<(hood E u v (u j)).card := by
      by_contra! h
      apply no
      rw [next,if_pos h]
      exact mem_image_of_mem v (in_group.mpr ⟨mj,rfl⟩)
    apply large.le.trans
    apply card_le_card_of_injOn (fun b => (u j,b))
    · intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨ma,he⟩ := in_group.mp ha
      exact in_group.mpr ⟨mem_image.mpr ⟨a,ma,Prod.ext he rfl⟩,rfl⟩
    exact fun _ _ _ _ h => congrArg Prod.snd h
  have hu : U.card*t≤W := by
    calc
      U.card*t=∑ _∈U,t := by simp
      _ ≤ ∑i∈U,(group P Prod.fst i).card := Finset.sum_le_sum deg
      _ ≤ P.card := sumgroup U P Prod.fst
      _ ≤ W := bound
  calc
    t*B.card ≤ t*(m*U.card) := Nat.mul_le_mul_left _ hv
    _ = U.card*t*m := by ring
    _ ≤ W*m := Nat.mul_le_mul_right _ hu
theorem bucket (hx:Set.InjOn X E) (hm:0< m) (he:∀a∈E,X a∈S) (i:ℕ) :
    (group E (fun x => key S m (X x)) i).card≤ m := by
  apply le_trans _ (capacity S hm i)
  refine card_le_card_of_injOn X ?_ (hx.mono (fun _ h => (in_group.mp h).1))
  intro j hj
  obtain ⟨ma,eq⟩ := in_group.mp hj
  exact in_group.mpr ⟨he j ma,eq⟩
theorem reverse [DecidableEq α] [DecidableEq β] {u:ι→α} {v:ι→β}
    (bound:(E.image fun a => (u a,v a)).card≤W) :
    (E.image fun a => (v a,u a)).card≤W := by
  have eq : E.image (fun a => (v a,u a)) =
      (E.image fun a => (u a,v a)).image Prod.swap := by rw [image_image];rfl
  rw [eq]
  exact card_image_le.trans bound
theorem chain {u v z:ι→ℕ} (uv:(E.image fun a => (u a,v a)).card≤W)
    (vz:(E.image fun a => (v a,z a)).card≤W)
    (bu:∀i,(group E u i).card≤ m) (bv:∀i,(group E v i).card≤ m) (t:ℕ) :
    ∃f:ℕ→Finset ℕ, (∀i,(f i).card≤t^2) ∧ t*(E.filter fun a => z a ∉ f (u a)).card≤2*W*m := by
  let f := fun i => (next E u v t i).biUnion (next E v z t)
  have card (i) : (f i).card≤t^2 := by
    calc
      (f i).card ≤ ∑ j∈next E u v t i,(next E v z t j).card := card_biUnion_le
      _ ≤ ∑ _∈next E u v t i,t := sum_le_sum (fun j _ => next_size _ _ _ _ _)
      _ ≤ t^2 := by simp only [sum_const,nsmul_eq_mul,pow_two];exact Nat.mul_le_mul_right _ (next_size _ _ _ _ _)
  refine ⟨f,card,?_⟩
  have sub : (E.filter fun a => z a∉f (u a)) ⊆ miss E u v t ∪ miss E v z t := by
    intro i hi
    obtain ⟨mi,no⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases h:v i∈next E u v t (u i)
    · exact .inr (mem_filter.mpr ⟨mi,fun hz => no (mem_biUnion.mpr ⟨v i,h,hz⟩)⟩)
    exact .inl (mem_filter.mpr ⟨mi,h⟩)
  apply (Nat.mul_le_mul_left t ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.mul_add]
  exact (Nat.add_le_add (trim (W:=W) bu uv t) (trim (W:=W) bv vz t)).trans (le_of_eq (by ring))
theorem fib_inj {p:ℝ} (h:Set.InjOn (fun i => (X i,P i)) E) :
    Set.InjOn X (group E P p) := by
  intro i hi j hj e
  obtain ⟨mi,ei⟩ := in_group.mp hi
  obtain ⟨mj,ej⟩ := in_group.mp hj
  exact h mi mj (Prod.ext e (ei.trans ej.symm))
theorem branches (h:Input D J n E X Z P a Y) (hm:0< m) (t:ℕ) (p:ℝ) :
    ∃f:ℕ→Finset ℕ,(∀i,(f i).card≤t^2) ∧
    t*((group E P p).filter fun e => key (E.image X) m (X e) ∉ f (key (E.image Z) m (Z e))).card
      ≤ 2*(factor (2*D)*(n/m+1))*m := by
  let S := group E P p
  have mem (i) (hi:i∈S) : i∈E := (in_group.mp hi).1
  have proj (i) (hi:i∈S) : P i=p := (in_group.mp hi).2
  have hX i hi := mem_image_of_mem X (mem i hi)
  have hZ i hi := mem_image_of_mem Z (mem i hi)
  have ha (i) (hi:i∈S) := mem_image_of_mem a hi
  have sizeS : S.card≤n :=
    (card_le_card_of_injOn X (fun i hi => hX i hi) (fib_inj h.xp)).trans h.nx
  have sizeA : (S.image a).card≤n := card_image_le.trans sizeS
  obtain ⟨f,nf,df,ef⟩ := h.fx
  obtain ⟨g,ng,dg,eg⟩ := h.fz
  have fx (i) (hi:i∈S) : CapImplicit101.ev (shift p (Y p) f) (X i) (a i)=0 := by
    rw [shifted,←proj i hi,h.vx i (mem i hi),add_sub_cancel]
    exact ef i (mem i hi)
  have fz (i) (hi:i∈S) : CapImplicit101.ev (shift p (Y p) g) (Z i) (a i)=0 := by
    rw [shifted,←proj i hi,h.vz i (mem i hi),add_sub_cancel]
    exact eg i (mem i hi)
  have x := grid h.nx sizeA hX ha m (shift_degree _ _ df) (shift_nz _ _ nf) fx
  have z := grid h.nz sizeA hZ ha m (shift_degree _ _ dg) (shift_nz _ _ ng) fz
  exact chain z (reverse x) (bucket (fib_inj h.zp) hm hZ) (bucket (fib_inj h.mp) hm ha) t
def price (D J:ℕ) := 8*J*factor (2*D)
theorem affordable (_hm:0< m) (hn:m≤n) :
    (n/m+1)*m ≤ 2*n := by
  rw [add_mul,one_mul]
  have h := Nat.div_mul_le_self n m
  omega
theorem steer (h:Input D J n E X Z P a Y) (_hj:0<J) (hm:0< m) (hn:m≤n) :
    ∃(G:Finset ι) (f:ℝ→ℕ→Finset ℕ), G⊆E ∧ n^2≤2*J*G.card ∧
      (∀p i,(f p i).card≤price D J^2) ∧
      ∀x∈G,key (E.image X) m (X x)∈f (P x) (key (E.image Z) m (Z x)) := by
  let t := price D J
  let F := factor (2*D)
  choose f hf cost using branches h hm t
  let good (e:ι) := key (E.image X) m (X e)∈f (P e) (key (E.image Z) m (Z e))
  let G := E.filter good
  let B := E.filter (fun x => ¬good x)
  refine ⟨G,f,filter_subset _ _,?_,hf,fun _ he => (mem_filter.mp he).2⟩
  have loc (p:ℝ) : t*(B.filter (fun x => P x=p)).card≤2*(F*(n/m+1))*m := by
    apply le_trans _ (cost p)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hx,px⟩ := mem_filter.mp hx
    obtain ⟨me,ng⟩ := mem_filter.mp hx
    unfold good at ng
    rw [px] at ng
    exact mem_filter.mpr ⟨in_group.mpr ⟨me,px⟩,ng⟩
  have ub : t*B.card≤4*F*n^2 := by
    have into : Set.MapsTo P B (E.image P) :=
      fun i hi => mem_image_of_mem P (mem_filter.mp hi).1
    calc
      t*B.card=∑p∈E.image P,t*(B.filter fun x => P x=p).card := by
        rw [card_eq_sum_card_fiberwise into,Finset.mul_sum]
      _ ≤ ∑ _∈E.image P,2*(F*(n/m+1))*m := sum_le_sum (fun p _ => loc p)
      _ = (E.image P).card*(2*F*((n/m+1)*m)) := by simp only [sum_const,smul_eq_mul];ring
      _ ≤ n*(2*F*(2*n)) := Nat.mul_le_mul h.np (Nat.mul_le_mul_left _ (affordable hm hn))
      _ = 4*F*n^2 := by ring
  have loss : 2*J*B.card≤n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*F by unfold F factor;positivity)
    convert ub using 1
    unfold t price F
    ring
  have eq : G.card + B.card=E.card := card_filter_add_card_filter_not good
  have den := h.dense
  rw [←eq,Nat.mul_add] at den
  rw [Nat.mul_assoc] at loss ⊢
  omega
end
end CapGridTrim101
end

/- CapGridPaths101 -/
section
namespace CapGridPaths101
open Filter Classical
noncomputable section
open Finset CapGridBins101 CapGridCount101 CapGridData101 CapGridTrim101
variable {ι α β:Type} {E G:Finset ι} {n m D J L:ℕ} {X Z P a:ι→ℝ} {Y:ℝ→ℝ}
def paths (G:Finset ι) (Z:ι→ℝ) :=
  (G ×ˢ G).filter fun r => r.1≠r.2 ∧ Z r.1=Z r.2
@[simp] theorem in_paths {r:ι×ι} : r∈paths G Z ↔ Path G Z r := by
  simp [CapGridData101.Path,paths,and_assoc]
theorem cauchy (G:Finset ι) (Z:ι→ℝ) :
    G.card^2≤(G.image Z).card*((paths G Z).card+G.card) := by
  let s := G.image Z
  let f (z:ℝ) := G.filter fun i => Z i=z
  let H := (G ×ˢ G).filter fun r => Z r.1=Z r.2
  have into : Set.MapsTo Z G s := fun i hi => mem_image_of_mem Z hi
  have mass : G.card=∑z∈s,(f z).card := card_eq_sum_card_fiberwise into
  have hm : Set.MapsTo (fun r:ι×ι => Z r.1) H s :=
    fun _ hr => into (mem_product.mp (mem_filter.mp hr).1).1
  have eq : H.card=∑z∈s,(f z).card^2 := by
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro z _
    have he : H.filter (fun r => Z r.1=z)=f z ×ˢ f z := by
      ext r
      simp only [H,f,mem_filter,mem_product]
      grind
    rw [he,card_product,pow_two]
  have small : H.card≤(paths G Z).card+G.card := by
    let diag := G.image fun i => (i,i)
    have sub : H⊆paths G Z ∪ diag := by
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨ml,mr⟩ := mem_product.mp m
      apply mem_union.mpr
      by_cases ne:r.1=r.2
      · exact .inr (mem_image.mpr ⟨r.1,ml,Prod.ext rfl ne⟩)
      exact .inl (in_paths.mpr ⟨ml,mr,ne,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  apply le_trans _ (Nat.mul_le_mul_left _ small)
  rw [mass,eq]
  simpa [s] using sum_mul_sq_le_sq_mul_sq s (fun _ => 1:ℝ→ℕ) (fun z => (f z).card)
theorem path_mass (h:Input D J n E X Z P a Y) (hj:0<J)
    (hg:G⊆E) (den:n^2≤2*J*G.card) (hn:8*J^2≤n) :
    n^3 ≤ 8*J^2*(paths G Z).card := by
  have sz : G.card ≤ n^2 := by
    apply (card_le_card hg).trans
    rw [pow_two]
    apply le_trans _ (Nat.mul_le_mul h.nx h.nz)
    rw [←card_product]
    exact card_le_card_of_injOn _ (fun x hx => mem_product.mpr
      ⟨mem_image_of_mem X hx,mem_image_of_mem Z hx⟩) h.xz
  have z : (G.image Z).card≤n := (card_le_card (image_mono Z hg)).trans h.nz
  have hi : n*n^3 ≤ n*(4*J^2*((paths G Z).card+n^2)) := by
    calc
      n*n^3=(n^2)^2 := by ring
      _ ≤ (2*J*G.card)^2 := Nat.pow_le_pow_left den _
      _ = 4*J^2*G.card^2 := by ring
      _ ≤ 4*J^2*((G.image Z).card*((paths G Z).card + G.card)) :=
          Nat.mul_le_mul_left _ (cauchy G Z)
      _ ≤ 4*J^2*(n*((paths G Z).card+n^2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul z (Nat.add_le_add_left sz _))
      _ = _ := by ring
  have hpos : 0<n := (show 0<8*J^2 by positivity).trans_le hn
  have hh := Nat.le_of_mul_le_mul_left hi hpos
  have hh' : 8*J^2*n^2≤n^3 := (Nat.mul_le_mul_right _ hn).trans (le_of_eq (by ring))
  nlinarith only [hh,hh']
def code (E:Finset ι) (X Z P:ι→ℝ) (m:ℕ) (r:ι×ι) :=
  ((P r.1,P r.2,key (E.image Z) m (Z r.1)),
    key (E.image X) m (X r.1),key (E.image X) m (X r.2))
theorem patterns {f:ℝ→ℕ→Finset ℕ} (h:Input D J n E X Z P a Y) (hg:G⊆E)
    (hf:∀p i,(f p i).card≤price D J^2)
    (hn:∀x∈G,key (E.image X) m (X x)∈f (P x) (key (E.image Z) m (Z x))) :
    ((paths G Z).image (code E X Z P m)).card ≤
      (price D J)^4 * (n^2 * (n/m+1)) := by
  let u := key (E.image Z) m
  let H := (E.image P) ×ˢ ((E.image P) ×ˢ (E.image Z).image u)
  have hh : H.card≤n^2*(n/m+1) := by
    have hw := (width (E.image Z) m).trans
      (Nat.add_le_add_right (Nat.div_le_div_right h.nz) 1)
    unfold H
    rw [card_product,card_product,pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul h.np (Nat.mul_le_mul h.np hw)
  apply le_trans _ (Nat.mul_le_mul_left _ hh)
  apply size Prod.fst
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨e,e',_,_⟩ := in_paths.mp hr
    exact mem_product.mpr ⟨mem_image_of_mem P (hg e),mem_product.mpr
      ⟨mem_image_of_mem P (hg e'),mem_image_of_mem u (mem_image_of_mem Z (hg e))⟩⟩
  intro b _
  have upper : (f b.1 b.2.2 ×ˢ f b.2.1 b.2.2).card≤price D J^4 := by
    rw [card_product]
    exact (Nat.mul_le_mul (hf _ _) (hf _ _)).trans (le_of_eq (by ring))
  apply le_trans _ upper
  apply card_le_card_of_injOn Prod.snd
  · intro a ha
    obtain ⟨h₁,he⟩ := in_group.mp ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₁
    obtain ⟨e,e',_,eq⟩ := in_paths.mp hr
    rw [←he]
    apply mem_product.mpr
    exact ⟨hn _ e,by simpa only [code,eq] using hn _ e'⟩
  intro x hx y hy eq
  exact Prod.ext ((in_group.mp hx).2.trans (in_group.mp hy).2.symm) eq
def rich (S:Finset α) (k:α→β) (L:ℕ) := S.filter fun i => L≤(group S k (k i)).card
theorem losses (S:Finset α) (k:α→β) [DecidableEq β] (L:ℕ) :
    S.card≤(rich S k L).card+L*(S.image k).card := by
  let small := S.filter fun i => ¬ L≤(group S k (k i)).card
  have he : (rich S k L).card + small.card = S.card := card_filter_add_card_filter_not _
  rw [←he]
  apply Nat.add_le_add_left
  apply size k (fun x hx => mem_image_of_mem k (mem_filter.mp hx).1)
  intro b _
  by_cases h:(group small k b).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨m,hk⟩ := in_group.mp hx
    have al := lt_of_not_ge (mem_filter.mp m).2
    rw [hk] at al
    apply le_trans _ al.le
    exact card_le_card (fun _ hi => in_group.mpr ⟨(mem_filter.mp
      (in_group.mp hi).1).1,(in_group.mp hi).2⟩)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _
theorem choose_paths (S:Finset α) (k:α→β) (L:ℕ) :
    ∃B:α→Fin L→α,∀r∈rich S k L,Function.Injective (B r) ∧
      ∀i,B r i∈S ∧ k (B r i)=k r := by
  have aux (r:α) : ∃f:Fin L→α,r∉rich S k L ∨ Function.Injective f ∧
      ∀i,f i∈S ∧ k (f i)=k r := by
    by_cases h:r∈rich S k L
    · let T := group S k (k r)
      have hc : Fintype.card (Fin L)≤Fintype.card T := by
        rw [Fintype.card_fin,Fintype.card_coe]
        exact (mem_filter.mp h).2
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
      exact ⟨fun i => (e i).val,Or.inr
        ⟨fun _ _ he => e.injective (Subtype.ext he),fun i => in_group.mp (e i).property⟩⟩
    exact ⟨fun _ => r,Or.inl h⟩
  choose f hf using aux
  exact ⟨f,fun r hr => (hf r).resolve_left (fun hn => hn hr)⟩
def len (D J L:ℕ) := 32*J^2*L*(price D J)^4+1
theorem density {f:ℝ→ℕ→Finset ℕ} (h:Input D J n E X Z P a Y)
    (hj:0<J) (hg:G⊆E) (den:n^2≤2*J*G.card) (hn:8*J^2≤n)
    (hf:∀p i,(f p i).card≤price D J^2)
    (hs:∀x∈G,key (E.image X) m (X x)∈f (P x) (key (E.image Z) m (Z x)))
    (hm:m=len D J L) (hn':m≤n) :
    n^3 ≤ 16*J^2*(rich (paths G Z) (code E X Z P m) L).card := by
  have lb := path_mass h hj hg den hn
  have qr := patterns h hg hf hs
  have pos : 0< m := by rw [hm];unfold len;omega
  have ub : 16*J^2*(L*((paths G Z).image (code E X Z P m)).card) ≤ n^3 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ 16*J^2*(L*((price D J)^4*(n^2*(n/m+1))))*m := by gcongr
      _ = (16*J^2*L*(price D J)^4)*n^2*((n/m+1)*m) := by ring
      _ ≤ (16*J^2*L*(price D J)^4)*n^2*(2*n) :=
        Nat.mul_le_mul_left _ (affordable pos hn')
      _ = n^3*(32*J^2*L*(price D J)^4) := by ring
      _ ≤ n^3*m := Nat.mul_le_mul_left _ (by rw [hm];unfold len;omega)
  have split := Nat.mul_le_mul_left (8*J^2) (losses (paths G Z) (code E X Z P m) L)
  rw [Nat.mul_add] at split
  rw [show 16*J^2=2*(8*J^2) by ring,Nat.mul_assoc] at ub ⊢
  omega
end
end CapGridPaths101
end

/- CapGrid101 -/
section
namespace CapGrid101
open Filter Classical
noncomputable section
open Finset CapGridBins101 CapGridCount101 CapGridData101 CapGridTrim101 CapGridPaths101
variable {ι:Type} {E G:Finset ι} {n m D J L:ℕ} {X Z P a:ι→ℝ} {Y:ℝ→ℝ}
theorem valid (hg:G⊆E) {r:ι×ι} (h:r∈paths G Z) : CapGridData101.Path E Z r := by
  obtain ⟨a,b,c,d⟩ := in_paths.mp h
  exact ⟨hg a,hg b,c,d⟩
theorem build (h:Input D J n E X Z P a Y) (hm:0< m) (hg:G⊆E) {K:ℕ}
    (den:n^3≤K*(rich (paths G Z) (code E X Z P m) L).card) :
    ∃ R U V B, Output L m K n E X Z P R U V B := by
  let S := paths G Z
  let k := code E X Z P m
  let R := rich S k L
  obtain ⟨B,hB⟩ := choose_paths S k L
  have base (r) (hr:r∈R) : CapGridData101.Path E Z r :=
    valid hg (mem_filter.mp hr).1
  have hit (r) (hr:r∈R) (i) : CapGridData101.Path E Z (B r i) :=
    valid hg ((hB r hr).2 i).1
  have pivot (r) (hr:r∈R) (i) : P (B r i).1=P r.1 ∧ P (B r i).2=P r.2 := by
    have eq := ((hB r hr).2 i).2
    exact ⟨congrArg (fun t => t.1.1) eq,congrArg (fun t => t.1.2.1) eq⟩
  refine ⟨R,link (E.image X) m,link (E.image Z) m,B,
    den,link_size _ hm,link_size _ hm,symmetric,symmetric,base,hit,pivot,?_,?_⟩
  · intro r hr i
    have eq := ((hB r hr).2 i).2
    obtain ⟨a,b,_⟩ := base r hr
    obtain ⟨c,d,_⟩ := hit r hr i
    exact ⟨linked.mpr ⟨mem_image_of_mem X a,mem_image_of_mem X c,congrArg (fun t => t.2.1) eq⟩,
      linked.mpr ⟨mem_image_of_mem X b,mem_image_of_mem X d,congrArg (fun t => t.2.2) eq⟩,
      linked.mpr ⟨mem_image_of_mem Z a,mem_image_of_mem Z c,congrArg (fun t => t.1.2.2) eq⟩⟩
  intro r hr i j hz
  obtain ⟨a,b,_,zi⟩ := hit r hr i
  obtain ⟨c,d,_,zj⟩ := hit r hr j
  apply (hB r hr).1
  exact Prod.ext
    (h.zp a c (Prod.ext hz ((pivot r hr i).1.trans (pivot r hr j).1.symm)))
    (h.zp b d (Prod.ext (zi.symm.trans (hz.trans zj)) ((pivot r hr i).2.trans (pivot r hr j).2.symm)))
theorem grid (D J L:ℕ) (hJ:0<J) : Grid D J L := by
  let m := len D J L
  have hm:0< m := by unfold m len;omega
  refine ⟨m,16*J^2,m+8*J^2,hm,by positivity,by omega,?_⟩
  intro ι n E X Z P a Y hn h
  obtain ⟨G,f,hg,den,hf,hs⟩ := steer h hJ hm (by omega)
  exact build h hm hg (density h hJ hg den (by omega) hf hs rfl (by omega))
end
end CapGrid101
end

/- CapConic101 -/
section
namespace CapConic101
open CapImplicit101 MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {F:Type} [Field F]
abbrev Six (F:Type) := Fin 6 → F
def form (c:Six F) (x y:F) :=
  c 0+c 1*x+c 2*y+c 3*x*x+c 4*x*y+c 5*y*y
def poly (c:Six ℝ) : Poly :=
  C (c 0)+C (c 1)*X false+C (c 2)*X true+C (c 3)*X false*X false+
    C (c 4)*X false*X true+C (c 5)*X true*X true
theorem eval_poly (c:Six ℝ) (x y:ℝ) : ev (poly c) x y=form c x y := by
  simp only [ev,poly,map_add,map_mul,eval_C,eval_X]
  rfl
theorem degree (c:Six ℝ) : (poly c).totalDegree≤2 := by
  have l (a:ℝ) (j:Bool) : (C a*X j).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have q (a:ℝ) (i j:Bool) : (C a*X i*X j).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (l a i) (show (X j:Poly).totalDegree≤1 by simp))
  have plus {P Q:Poly} (h:P.totalDegree≤2) (g:Q.totalDegree≤2) :=
    (totalDegree_add P Q).trans (max_le h g)
  exact plus (plus (plus (plus (plus (by simp) ((l _ _).trans (by decide)))
    ((l _ _).trans (by decide))) (q _ _ _)) (q _ _ _)) (q _ _ _)
theorem poly_ne {c:Six ℝ} (hc:c≠0) : poly c≠0 := by
  intro he
  have h (x y:ℝ) : form c x y=0 := by rw [←eval_poly,he];exact map_zero _
  have h₀:=h 0 0
  have h₁:=h 1 0
  have h₂:=h 0 1
  have h₃:=h (-1) 0
  have h₄:=h 1 1
  have h₅:=h 0 (-1)
  unfold form at h₀ h₁ h₂ h₃ h₄ h₅
  apply hc
  funext i
  change c i=0
  fin_cases i
  · change c 0=0
    linear_combination h₀
  · change c 1=0
    linear_combination (h₁-h₃)/2
  · change c 2=0
    linear_combination (h₂-h₅)/2
  · change c 3=0
    linear_combination (h₁+h₃)/2 - h₀
  · change c 4=0
    linear_combination h₄-h₁-h₂+h₀
  · change c 5=0
    linear_combination (h₂+h₅)/2 - h₀
def mult (m b n d:ℝ) : Six ℝ :=
  ![b*d, m*d+n*b,-b-d,m*n,-m-n,1]
theorem mult_eval (m b n d x y:ℝ) :
    form (mult m b n d) x y=(y-m*x-b)*(y-n*x-d) := by
  simp [form,mult]
  ring
def frame (x y:Fin 5→ℝ) : Six ℝ →ₗ[ℝ] (Fin 5→ℝ) where
  toFun c := fun i=>form c (x i) (y i)
  map_add' := by intro u v;funext i;simp [form];ring
  map_smul' := by intro r u;funext i;simp [form];ring
def Arc (x y:Fin 5→ℝ) :=
  ∀i j k:Fin 5,i≠j→i≠k→j≠k→∀a b:ℝ,y i=a*x i+b→y j=a*x j+b→y k≠a*x k+b
theorem pair (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y)
    (i:Fin 5) (j k:Fin 4) (hjk:j≠k) :
    ∃m b:ℝ,y i-m*x i-b≠0 ∧ y (i.succAbove j)-m*x (i.succAbove j)-b=0 ∧
      y (i.succAbove k)-m*x (i.succAbove k)-b=0 := by
  have hne : i.succAbove j ≠ i.succAbove k :=
    fun h=>hjk (Fin.succAbove_right_injective h)
  let m := (y (i.succAbove j)-y (i.succAbove k))/(x (i.succAbove j)-x (i.succAbove k))
  let b := y (i.succAbove j)-m*x (i.succAbove j)
  have l : y (i.succAbove j)=m*x (i.succAbove j)+b := by unfold b;ring
  have r : y (i.succAbove k)=m*x (i.succAbove k)+b := by
    have e : m*(x (i.succAbove j)-x (i.succAbove k))=y (i.succAbove j)-y (i.succAbove k) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.ne hne))
    linear_combination l + e
  have o := ha _ _ i hne (i.succAbove_ne j) (i.succAbove_ne k) m b l r
  exact ⟨m,b,fun h=>o (by linear_combination h),by linear_combination l,by linear_combination r⟩
theorem interpolate (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y) :
    Function.Surjective (frame x y) := by
  intro f
  have single (i:Fin 5) : ∃w:Six ℝ,frame x y w=Pi.single i (f i) := by
    obtain ⟨m,b,l,l₀,l₁⟩:=pair x y hx ha i 0 1 (by decide)
    obtain ⟨n,d,r,r₂,r₃⟩:=pair x y hx ha i 2 3 (by decide)
    let w:=mult m b n d
    have e (j:Fin 5) : frame x y w j=(y j-m*x j-b)*(y j-n*x j-d) := mult_eval _ _ _ _ _ _
    refine ⟨(f i/frame x y w i) • w,?_⟩
    rw [map_smul]
    funext j
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases h:j=i
    · subst j
      rw [if_pos rfl,div_mul_cancel₀ _ (by rw [e];exact mul_ne_zero l r)]
    rw [if_neg h,e j]
    obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq h
    fin_cases k
    · change _ * ((y (i.succAbove 0)-m*x (i.succAbove 0)-b)*_) = _
      rw [l₀,zero_mul,mul_zero]
    · change _ * ((y (i.succAbove 1)-m*x (i.succAbove 1)-b)*_) = _
      rw [l₁,zero_mul,mul_zero]
    · change _ * (_*(y (i.succAbove 2)-n*x (i.succAbove 2)-d)) = _
      rw [r₂,mul_zero,mul_zero]
    · change _ * (_*(y (i.succAbove 3)-n*x (i.succAbove 3)-d)) = _
      rw [r₃,mul_zero,mul_zero]
  choose w hw using single
  refine ⟨∑i,w i,?_⟩
  rw [map_sum]
  funext j
  simp [hw,Finset.sum_apply,Pi.single_apply]
theorem determine (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y) :
    ∃ f:Poly,f≠0 ∧ f.totalDegree≤2 ∧ ∀ c:Six ℝ,c≠0 →
      (∀i,form c (x i) (y i)=0) → ∀a b,form c a b=0 → ev f a b=0 := by
  have rank := (frame x y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (interpolate x y hx ha),finrank_top,Module.finrank_pi,
    Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at rank
  have one : Module.finrank ℝ (frame x y).ker=1 := by omega
  have : Nontrivial (frame x y).ker := Module.finrank_pos_iff.mp (by rw [one]; decide)
  obtain ⟨u,hu⟩:=exists_ne (0:(frame x y).ker)
  have hu₀ : u.val≠0 := fun e => hu (Subtype.ext e)
  refine ⟨poly u.val,poly_ne hu₀,degree _,?_⟩
  intro c hc he a b h
  let w : (frame x y).ker := ⟨c,LinearMap.mem_ker.mpr (funext he)⟩
  have hw : w≠0 := fun e=>hc (congrArg Subtype.val e)
  obtain ⟨s,hs⟩:=(finrank_eq_one_iff_of_nonzero' w hw).mp one u
  have eq : s • c=u.val := congrArg Subtype.val hs
  rw [eval_poly,←eq]
  simp only [form,Pi.smul_apply,smul_eq_mul] at *
  linear_combination s*h
end
end CapConic101
end

/- CapArc101 -/
section
namespace CapArc101
open CapImplicit101 CapConic101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {Y:ℝ→ℝ} {T S:Finset ℝ} {x y m b:ℝ}
def line (Y:ℝ→ℝ) (T:Finset ℝ) (m b:ℝ) :=
  T.filter (fun x=>Y x=m*x+b)
def Thin (Y:ℝ→ℝ) (S:Finset ℝ) :=
  ∀m b,(line Y S m b).card≤4
def Clear (Y:ℝ→ℝ) (T:Finset ℝ) :=
  ∀m b,(line Y T m b).card≤2
def chord (Y:ℝ→ℝ) (x y:ℝ) := (Y x-Y y)/(x-y)
def offset (Y:ℝ→ℝ) (x y:ℝ) := Y x-chord Y x y*x
theorem canonical (hne:x≠y) (hx:Y x=m*x+b) (hy:Y y=m*y+b) :
    chord Y x y=m ∧ offset Y x y=b := by
  have e : chord Y x y=m := by
    rw [chord,div_eq_iff (sub_ne_zero.mpr hne),hx,hy];ring
  exact ⟨e,by rw [offset,e,hx];ring⟩
theorem Thin.sub (h:Thin Y S) (hs:T⊆S) : Thin Y T :=
  fun m b=>(Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h m b)
theorem select (h:Thin Y S) (hn:69≤S.card) (k:ℕ) (hk:k≤5) :
    ∃T:Finset ℝ,T⊆S ∧ T.card=k ∧ Clear Y T := by
  induction k with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,fun _ _=>by simp [line]⟩
  | succ k ih =>
    obtain ⟨T,ht,he,hc⟩:=ih (by omega)
    let bad := fun a:ℝ×ℝ=>line Y S (chord Y a.1 a.2) (offset Y a.1 a.2)
    let A := T ∪ (T×ˢT).biUnion bad
    have le : A.card≤k+k*k*4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add he.le ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _∈T×ˢT,4 := Finset.sum_le_sum (fun _ _=>h _ _)
        _ = _ := by simp [he]
    have lt : A.card<S.card := by
      have h₁ : k*k≤4*4 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨v,hv,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    have n : v∉T := fun hv'=>ho (Finset.mem_union_left _ hv')
    refine ⟨insert v T,Finset.insert_subset hv ht,by rw [Finset.card_insert_of_notMem n,he],?_⟩
    intro m b
    by_cases step:Y v=m*v+b
    · have h1 : (line Y T m b).card≤1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨xt,ey⟩:=Finset.mem_filter.mp hx
        obtain ⟨yt,ez⟩:=Finset.mem_filter.mp hy
        by_contra ne
        obtain ⟨em,eb⟩:=canonical ne ey ez
        apply ho
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_product.mpr ⟨xt,yt⟩,?_⟩
        change v∈line Y S (chord Y x y) (offset Y x y)
        rw [em,eb]
        exact Finset.mem_filter.mpr ⟨hv,step⟩
      rw [line,Finset.filter_insert,if_pos step]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h1 1)
    rw [line,Finset.filter_insert,if_neg step]
    exact hc m b
theorem determine (h:Thin Y S) (hn:69≤S.card) :
    ∃f:Poly,f≠0 ∧ f.totalDegree≤2 ∧ ∀ c:Six ℝ,c≠0 →
      (∀x∈S,form c x (Y x)=0) → ∀a b,form c a b=0 → ev f a b=0 := by
  obtain ⟨T,ht,he,hc⟩:=select h hn 5 le_rfl
  let e:Fin 5≃T := (Finset.equivFinOfCardEq he).symm
  let p:Fin 5→ℝ := fun i=>(e i).val
  have hp : Function.Injective p := fun _ _ eq=>e.injective (Subtype.ext eq)
  have arc : Arc p (Y ∘ p) := by
    intro i j k ij ik jk m b a t l
    have h₁ : ({p i,p j,p k}:Finset ℝ) ⊆ line Y T m b :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨(e i).property,a⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨(e j).property,t⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨(e k).property,l⟩)))
    have h₂ := (Finset.card_le_card h₁).trans (hc m b)
    simp [hp.ne ij,hp.ne ik,hp.ne jk] at h₂
  obtain ⟨f,nz,hd,hf⟩:=CapConic101.determine p _ hp arc
  exact ⟨f,nz,hd,fun c hn h₀=>hf c hn (fun i=>h₀ _ (ht (e i).property))⟩
def Scarce (Y:ℝ→ℝ) (S:Finset ℝ) (d k:ℕ) :=
  ∀f:Poly,f≠0→f.totalDegree≤d → (S.filter (fun x=>ev f x (Y x)=0)).card≤k
theorem nearby {P W:Finset ℝ} {k b:ℕ} (h:Thin Y S) (hw:W.card≤b)
    (hp:Scarce Y P 2 k) :
    ∃A:Finset ℝ,A.card≤2^b*k ∧ ∀p∈P,∀Z:Finset ℝ,Z⊆W→Z⊆S→69≤Z.card →
      ∀c:Six ℝ,c≠0→form c p (Y p)=0→(∀z∈Z,form c z (Y z)=0)→p∈A := by
  have each (Z:Finset ℝ) :
      ∃A:Finset ℝ,A.card≤k ∧ ∀p∈P,Z⊆S→69≤Z.card →
        ∀c:Six ℝ,c≠0→form c p (Y p)=0→(∀z∈Z,form c z (Y z)=0)→p∈A := by
    by_cases hz:Z⊆S ∧ 69≤Z.card
    · obtain ⟨f,nz,hd,hh⟩:=determine (h.sub hz.1) hz.2
      exact ⟨_,hp f nz hd,fun p h₀ _ _ c n h₁ h₂=>Finset.mem_filter.mpr
        ⟨h₀,hh c n h₂ _ _ h₁⟩⟩
    exact ⟨∅,by simp,fun _ _ hs hn=>(hz ⟨hs,hn⟩).elim⟩
  choose C hC useC using each
  refine ⟨W.powerset.biUnion C,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _∈W.powerset,k := Finset.sum_le_sum fun _ _=>hC _
      _ = 2^W.card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
  exact fun p ep Z zw zs hn c n hp hz =>
    Finset.mem_biUnion.mpr ⟨Z,Finset.mem_powerset.mpr zw,useC Z p ep zs hn c n hp hz⟩
end
end CapArc101
end

/- CapGridRecord101 -/
section
namespace CapGridRecord101
open Filter Classical
noncomputable section
open CapImplicit101 CapGridData101 CapArc101
variable {ι:Type} {n J D:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}
structure Record (D n:ℕ) (E:Finset ι) (role:Fin 4→ι→ℝ) (A:ι→ℝ) (Y:ℝ→ℝ) : Prop where
  size : ∀i,(E.image (role i)).card≤n
  pair : ∀i j,i≠j → Set.InjOn (fun e => (role i e,role j e)) E
  slope : ∀i,Set.InjOn (fun e => (A e,role i e)) E
  diff : ∀i j,i≠j → ∀e∈E,role i e≠role j e
  line : ∀i j,∀e∈E,A e*(role i e-role j e)=Y (role i e)-Y (role j e)
  thin : ∀i,Thin Y (E.image (role i))
  curve : ∀i:Fin 4,i.val<2 → ∃ f:Poly,f≠0 ∧ f.totalDegree≤D ∧ ∀e∈E,
    ev f (role i e) (Y (role i e))=0
def Bound (D J:ℕ) :=
  ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → J*E.card<n^2
theorem Record.input (h:Record D n E role A Y) (den:n^2≤J*E.card) (p:Fin 4)
    (hx:0≠p) (hz:1≠p) :
    Input D J n E (role 0) (role 1) (role p) A Y :=
  ⟨den,h.size _,h.size _,h.size _,h.pair _ _ (by decide),h.pair _ _ hx,h.pair _ _ hz,
    h.slope _,h.slope _,h.diff _ _ hx,h.diff _ _ hz,h.line _ _,h.line _ _,
    h.curve 0 (by decide),h.curve 1 (by decide)⟩
end
end CapGridRecord101
end

/- CapGridLift101 -/
section
namespace CapGridLift101
open Filter Classical
noncomputable section
open CapImplicit101 CapVal101 CapGridPoly101 MvPolynomial
set_option maxHeartbeats 500000
variable {d:ℕ} {c:ℕ→ℝ}
abbrev Vec := XYZ→ℝ
def expn (l:List XYZ) : XYZ→₀ℕ := Finsupp.equivFunOnFinite.symm (fun i => l.count i)
theorem cons_exp (i:XYZ) (l:List XYZ) : expn (i::l) = Finsupp.single i 1 + expn l := by
  ext j
  simp [expn,List.count_cons,Finsupp.single_apply]
  split <;> omega
theorem eval_exp (l:List XYZ) (x:Vec) (a:ℝ) :
    eval x (monomial (expn l) a) = word x l*a := by
  induction l with
  | nil =>
    have eq : expn []=0 := by ext; simp [expn]
    rw [eq,← C_apply,eval_C];simp [word]
  | cons i l ih =>
    rw [cons_exp,← one_mul a,← monomial_mul,← X, map_mul,eval_X,ih]
    simp [word,mul_assoc]
def hom (d:ℕ) (c:ℕ→ℝ) :=
  ∑j∈(plane d).cols.toFinset,monomial (expn ((plane d).mon j)) (c j)
theorem hom_nz (h:∃j∈(plane d).cols,c j≠0) : hom d c≠0 := by
  obtain ⟨i,hi,hc⟩ := h
  intro e
  let s := expn ((plane d).mon i)
  have main : coeff s (hom d c) = c i := by
    rw [hom,coeff_sum]
    rw [Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)]
    · rw [coeff_monomial,if_pos rfl]
    intro j hj ne
    rw [coeff_monomial,if_neg]
    intro eq
    apply ne
    apply plane_unique d j i (List.mem_toFinset.mp hj) hi
    apply List.perm_iff_count.mpr
    intro k
    exact congrArg (fun (s:XYZ→₀ℕ) => s k) eq
  exact hc (by rw [←main,e,coeff_zero])
theorem hom_eval (x:Vec) : eval x (hom d c)=poly101 d c x := by
  unfold hom poly101 fs
  rw [map_sum,List.sum_toFinset _ (plane d).nd]
  simp only [eval_exp]
theorem hom_cont (f:MvPolynomial XYZ ℝ) (x y:ℝ) :
    Continuous (fun t:ℝ => eval ![x,y,t] f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp;exact continuous_const
  | add p q h k => simp only [map_add];exact h.add k
  | mul_X p i h =>
    simp only [map_mul,eval_X]
    apply h.mul
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    exact continuous_id
structure Lens where
  u : ℝ
  v : ℝ
  t : ℝ
namespace Lens
variable (l:Lens)
def h (a:Vec) := a 2+l.u*a 0+l.v*a 1
def x (a:Vec) := (a 0+l.t*a 1)/l.h a
def y (a:Vec) := a 1/l.h a
def pre (x y:ℝ) : Vec := ![x-l.t*y,y,1-l.u*(x-l.t*y)-l.v*y]
def linear : XYZ→Poly :=
  ![X false-C l.t*X true,X true,1-C l.u*(X false-C l.t*X true)-C l.v*X true]
def translated (d:ℕ) (c:ℕ→ℝ) := eval₂Hom C l.linear (hom d c)
theorem lens_eq {a:Vec} (ha:l.h a≠0) (i:XYZ) :
    l.h a*l.pre (l.x a) (l.y a) i=a i := by
  fin_cases i <;> simp [x,y,pre] <;> field_simp <;> try unfold h
  all_goals ring
theorem coordinate (x y:ℝ) (i:XYZ) : CapImplicit101.ev (l.linear i) x y=l.pre x y i := by
  fin_cases i <;> simp [linear,CapImplicit101.ev,atXY,pre]
theorem point (x y:ℝ) (f:MvPolynomial XYZ ℝ) :
    CapImplicit101.ev (eval₂Hom C l.linear f) x y = eval (l.pre x y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [CapImplicit101.ev]
  | add p q hp hq => simp only [CapImplicit101.ev,map_add] at *;rw [hp,hq]
  | mul_X p i hp =>
    have hh := l.coordinate x y i
    simp only [CapImplicit101.ev,eval₂Hom_X',map_mul,eval_X] at *
    rw [hp,hh]
theorem degree_one (i:XYZ) : (l.linear i).totalDegree≤1 := by
  have hx : ((X false:Poly)-C l.t*X true).totalDegree≤1 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  fin_cases i
  · exact hx
  · exact (totalDegree_X _).le
  change (1-C l.u*((X false:Poly)-C l.t*X true)-C l.v*X true).totalDegree≤1
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ((totalDegree_mul _ _).trans (by simp))
  apply (totalDegree_sub _ _).trans
  exact max_le (by simp) ((totalDegree_mul _ _).trans (by simpa))
theorem degree_word (p:List XYZ) (a:ℝ) :
    (eval₂Hom C l.linear (monomial (expn p) a)).totalDegree ≤ p.length := by
  induction p with
  | nil =>
    have eq : expn []=0 := by ext; simp [expn]
    rw [eq,←C_apply,eval₂Hom_C];simp
  | cons i p ih =>
    rw [cons_exp,← one_mul a,←monomial_mul,←X,map_mul,eval₂Hom_X',List.length_cons,Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (l.degree_one i) ih)
theorem degree (d:ℕ) (c:ℕ→ℝ) : (l.translated d c).totalDegree≤d := by
  unfold translated hom
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  exact (l.degree_word _ _).trans ((plane d).degree _ (List.mem_toFinset.mp hj)).le
theorem row {a:Vec} (ha:l.h a≠0) (p:List XYZ) :
    word a p=l.h a ^ p.length * word (l.pre (l.x a) (l.y a)) p := by
  induction p with
  | nil => simp [word]
  | cons i p ih =>
    simp only [word,List.map_cons,List.prod_cons,List.length_cons,pow_succ] at *
    rw [ih]
    nth_rw 1 [←l.lens_eq ha i]
    ring
theorem scaled {a:Vec} (ha:l.h a≠0) (d:ℕ) (c:ℕ→ℝ) :
    poly101 d c a=l.h a^d*CapImplicit101.ev (l.translated d c) (l.x a) (l.y a) := by
  rw [translated,point,hom_eval]
  unfold poly101 fs
  rw [←List.sum_toFinset _ (plane d).nd,←List.sum_toFinset _ (plane d).nd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [row l ha,(plane d).degree _ (List.mem_toFinset.mp hj),mul_assoc]
theorem nonzero (hc:∃j∈(plane d).cols,c j≠0) : l.translated d c ≠ 0 := by
  intro e
  apply hom_nz hc
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have eq : (fun t:ℝ => eval ![a 0,a 1,t] (hom d c)) = (fun _ => 0) := by
    apply Continuous.ext_on (dense_compl_singleton (-(l.u*a 0+l.v*a 1)))
      (hom_cont _ _ _) continuous_const
    intro t ht
    have hn : l.h ![a 0,a 1,t]≠0 := by
      intro h0
      change t+l.u*a 0+l.v*a 1=0 at h0
      apply ht
      exact show t=-(l.u*a 0+l.v*a 1) by linarith
    dsimp only
    rw [hom_eval,l.scaled hn,e,CapImplicit101.ev,map_zero,mul_zero]
  have lift : ![a 0,a 1,a 2]=a := by ext i;fin_cases i <;> rfl
  have hit := congrFun eq (a 2)
  rwa [lift] at hit
theorem vanishes {a:Vec} (ha:l.h a≠0) (hz:poly101 d c a=0) :
    CapImplicit101.ev (l.translated d c) (l.x a) (l.y a)=0 :=
  (mul_eq_zero.mp ((l.scaled ha d c).symm.trans hz)).resolve_left (pow_ne_zero _ ha)
end Lens
end
end CapGridLift101
end


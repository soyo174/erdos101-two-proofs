import EntryGeoCub101
/- CapFlatJets101 -/
section
namespace CapFlatJets101
open CapImplicit101 CapFlex101 Filter
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K F α β : Type} [Field K] [Field F] [Algebra K F] {u:Ultrafilter β} {a:β→α}
def fixedField (δ:Derivation K F F) : Subfield F where
  carrier := {z | δ z=0}
  mul_mem' := by
    intro x y hx hy
    change δ x=0 at hx
    change δ y=0 at hy
    change δ (x*y)=0
    simp [Derivation.leibniz,hx,hy]
  one_mem' := δ.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    exact (map_add δ x y).trans (by rw [show δ x=0 from hx,show δ y=0 from hy,zero_add])
  zero_mem' := map_zero δ
  neg_mem' := fun {x} hx=>(map_neg δ x).trans (by rw [show δ x=0 from hx,neg_zero])
  inv_mem' := fun {x} hx=>(δ.leibniz_inv x).trans (by rw [show δ x=0 from hx,smul_zero])
def withConstants (δ:Derivation K F F) : Derivation (fixedField δ) F F where
  toFun := δ
  map_add' := map_add δ
  map_smul' := by
    intro r x
    change δ (r.val*x)=r.val*δ x
    rw [Derivation.leibniz,show δ r.val=0 from r.property,smul_eq_mul,smul_zero,add_zero]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz
open Polynomial in
theorem free [CharZero F] (δ:Derivation K F F) (x:F) (dx:δ x=1)
    (p:Polynomial (fixedField δ)) (h:aeval x p=0) : p=0 := by
  by_cases d:p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero d] at h ⊢
    rw [aeval_C] at h
    rw [(map_eq_zero_iff _ (algebraMap (fixedField δ) F).injective).mp h,map_zero]
  have eq:=congrArg (withConstants δ) h
  rw [Derivation.map_aeval,map_zero,smul_eq_mul,show withConstants δ x=1 from dx,mul_one] at eq
  exact (derivative_ne_zero.mpr d (free δ x dx p.derivative eq)).elim
termination_by p.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt d
def frozen (δ:Motion u a) : (α→ℝ)→+*(fixedField δ) where
  toFun c := ⟨g u (c ∘ a),fixed u a δ c⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros;rfl
  map_mul' := by intros;rfl
def pull (δ:Motion u a) (m c:fixedField δ) :
    MvPolynomial Bool (α→ℝ) →+* Polynomial (fixedField δ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (frozen δ))
    (atXY Polynomial.X (Polynomial.C m * Polynomial.X + Polynomial.C c))
theorem along (δ:Motion u a) (m c:fixedField δ)
    (M B x:β→ℝ) (hm:m.val=g u M) (hc:c.val=g u B)
    (p:MvPolynomial Bool (α→ℝ)) :
    Polynomial.aeval (g u x) (pull δ m c p) =
      out u a x (fun b=>M b*x b+B b) p := by
  have add (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x (fun b=>M b*x b+B b) (r+s) =
        out u a x (fun b=>M b*x b+B b) r + out u a x (fun b=>M b*x b+B b) s := by
    simp only [out,ev,map_add]
    rfl
  have mul (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x (fun b=>M b*x b+B b) (r*s) =
        out u a x (fun b=>M b*x b+B b) r * out u a x (fun b=>M b*x b+B b) s := by
    simp only [out,ev,map_mul]
    rfl
  induction p using MvPolynomial.induction_on with
  | C t =>
    simp only [pull,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.aeval_C,out,ev,
      MvPolynomial.map_C,MvPolynomial.eval_C]
    rfl
  | add r s hr hs => rw [map_add,map_add,hr,hs,add]
  | mul_X r i hr =>
    rw [map_mul,map_mul,hr,mul]
    congr 1
    simp only [pull,MvPolynomial.eval₂Hom_X',out,ev,MvPolynomial.map_X,MvPolynomial.eval_X]
    cases i
    · exact Polynomial.aeval_X _
    change Polynomial.aeval _ (Polynomial.C m * Polynomial.X + Polynomial.C c)=_
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
    change m.val * g u x+c.val=_
    rw [hm,hc]
    rfl
def Straight (f:Poly) (j:Jet ℝ) :=
  ∀s:ℝ,ev f s (j.u*s+(j.y-j.u*j.x))=0
structure Critical (d:ℕ) where
  f : Poly
  j : Jet ℝ
  deg : f.totalDegree≤d
  reg : Regular f j
  flat : j.v=0
  extra : ¬Straight f j
def spec {d:ℕ} (b:Critical d) := (⟨b.f,b.deg⟩:{p:Poly // p.totalDegree≤d})
theorem critical (d:ℕ) : Bounded (@spec d) (fun b=>b.j.x) := by
  apply bound
  intro U δ dx
  let j := liftJet U (@Critical.j d)
  let M := fun b:Critical d=>b.j.u
  let B := fun b:Critical d=>b.j.y-b.j.u*b.j.x
  have h : Travels δ j :=
    travels δ _ (fun r=>r.val) (fun r=>r.property) (fun b=>b.reg)
  have dv : j.v=0 := same (u:=U) (s:=fun _=>0) (fun b:Critical d=>b.flat)
  have dm : δ j.u=0 := by rw [h.2.1,dv,zero_mul]
  have db : δ (j.y-j.u*j.x)=0 := by
    rw [map_sub,Derivation.leibniz,dm,smul_zero,add_zero,h.1,smul_eq_mul,sub_self]
  let m : fixedField δ := ⟨j.u,dm⟩
  let c : fixedField δ := ⟨j.y-j.u*j.x,db⟩
  obtain ⟨P,hP⟩ := package (fun r:{p:Poly // p.totalDegree≤d}=>r.val) (fun r=>r.property)
  have e (x:Critical d→ℝ) :
      Polynomial.aeval (g U x) (pull δ m c P) =
        g U (fun b=>ev b.f (x b) (M b*x b+B b)) := by
    rw [along δ m c M B x rfl rfl P]
    simp only [out,hP]
    rfl
  have zero : pull δ m c P=0 := by
    apply free δ _ dx
    rw [e]
    refine same (u:=U) (s:=fun _=>0) ?_
    intro b
    dsimp only [M,B]
    rw [add_sub_cancel]
    exact b.reg.1
  have hh (b:Critical d) : ∃s:ℝ,ev b.f s (M b*s+B b)≠0 :=
    not_forall.mp b.extra
  choose x hx using hh
  have he:=e x
  rw [zero,map_zero] at he
  exact diff (u:=U) (s:=fun _=>0) hx he.symm
end
end CapFlatJets101
end

/- CapSmooth101 -/
section
namespace CapSmooth101
open CapImplicit101 CapArc101 CapGridPoly101 CapFlatJets101 MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {d:ℕ} {P:Poly} {S:Finset ℝ} {Y:ℝ→ℝ}
def jet (Y:ℝ→ℝ) (p:Poly) (x:ℝ) : Jet ℝ :=
  let f:=fun q=>ev q x (Y x)
  let a:=pderiv false p
  let b:=pderiv true p
  let u:= -f a/f b
  let r:=f (pderiv false a)+f (pderiv true a)*u+
    (f (pderiv false b)+f (pderiv true b)*u)*u
  ⟨x,Y x,u,-r/f b⟩
theorem regular {x:ℝ} (zero:ev P x (Y x)=0) (ne:ev (pderiv true P) x (Y x)≠0) :
    Regular P (jet Y P x) := by
  refine ⟨zero,ne,?_,?_⟩ <;> simp only [jet,mul_div_cancel₀ _ ne,add_neg_cancel]
theorem slices (nz:P≠0) (hp:P.totalDegree≤d) :
    ∃x y:ℝ,x≠y ∧ (∃s:Finset ℝ,s.card≤d ∧ ∀t,ev P x t=0 → t∈s)
      ∧ (∃s:Finset ℝ,s.card≤d ∧ ∀t,ev P y t=0 → t∈s) := by
  have e : ∃x y:ℝ,ev P x y≠0 := by_contra (fun h=>nz (vanish (by simpa using h)))
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨S,_,h⟩:=zeroes (horizontal hp t) ⟨x,ht⟩
  obtain ⟨y,hy⟩:=Infinite.exists_notMem_finset (insert x S)
  have hxy:x≠y:=fun e=>hy (Finset.mem_insert.mpr (Or.inl e.symm))
  have nzy:ev P y t≠0:=fun e=>hy (Finset.mem_insert.mpr (Or.inr (h y e)))
  exact ⟨x,y,hxy,zeroes (vertical hp x) ⟨t,ht⟩,zeroes (vertical hp y) ⟨t,nzy⟩⟩
theorem straight (nz:P≠0) (hp:P.totalDegree≤d) (thin:Thin Y S) :
    ∃T:Finset ℝ,T.card≤d*d*4 ∧ ∀t∈S,Straight P (jet Y P t)→t∈T := by
  obtain ⟨x,y,ne,⟨X,hx,xt⟩,⟨Z,hz,zt⟩⟩:=slices nz hp
  let m:=fun a:ℝ×ℝ=>(a.1-a.2)/(x-y)
  let c:=fun a:ℝ×ℝ=>a.1-m a*x
  let hits:=fun a=>line Y S (m a) (c a)
  refine ⟨(X×ˢZ).biUnion hits,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _∈X×ˢZ,4 := Finset.sum_le_sum fun _ _=>thin _ _
      _ = X.card*Z.card*4 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hz)
  intro t ht hs
  let u:=(jet Y P t).u
  let b:=Y t-u*t
  let a:ℝ×ℝ:=(u*x+b,u*y+b)
  refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_product.mpr ⟨xt _ (hs x),zt _ (hs y)⟩,?_⟩
  have hm : m a=u := by
    dsimp only [m,a]
    rw [div_eq_iff (sub_ne_zero.mpr ne)];ring
  apply Finset.mem_filter.mpr
  refine ⟨ht,?_⟩
  unfold c
  rw [hm]
  change Y t=u*t+(u*x+b-u*x)
  unfold b
  ring
theorem bad_ordinates (d:ℕ) : ∃M:ℕ,∀{P:Poly} {Y:ℝ→ℝ} {S:Finset ℝ},
    P≠0 → P.totalDegree≤d → Thin Y S →
    ∃T:Finset ℝ,T.card≤M ∧ ∀x∈S,Regular P (jet Y P x)→(jet Y P x).v=0→x∈T := by
  obtain ⟨n,hn⟩:=critical d
  refine ⟨n+d*d*4,?_⟩
  intro P Y S nz degree thin
  obtain ⟨U,hu,f⟩:=hn ⟨P,degree⟩
  obtain ⟨V,hv,g⟩:=straight nz degree thin
  refine ⟨U∪V,(Finset.card_union_le _ _).trans (Nat.add_le_add hu hv),?_⟩
  intro x hx hr hz
  apply Finset.mem_union.mpr
  by_cases he:Straight P (jet Y P x)
  · exact .inr (g _ hx he)
  exact .inl (f ⟨P,jet Y P x,degree,hr,hz,he⟩ rfl)
end
end CapSmooth101
end

/- CapCurveRegular101 -/
section
namespace CapCurveRegular101
open CapImplicit101 CapGridData101 CapArc101 CapGridPoly101 CapGridRecord101 CapSmooth101
open MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A X:ι→ℝ} {Y:ℝ→ℝ}
def OnRole (d:ℕ) (E:Finset ι) (X:ι→ℝ) (Y:ℝ→ℝ) : Prop :=
  ∃f:Poly, f≠0 ∧ f.totalDegree≤d ∧ ∀e∈E,ev f (X e) (Y (X e))=0
def Ready (d:ℕ) (E:Finset ι) (X A:ι→ℝ) (Y:ℝ→ℝ) : Prop :=
  ∃f:Poly, f≠0 ∧ f.totalDegree≤d ∧ ∀e∈E,Regular f (jet Y f (X e)) ∧
    (jet Y f (X e)).v ≠ 0 ∧ (jet Y f (X e)).u ≠ A e
theorem OnRole.sub (h:OnRole d E X Y) (hs:F⊆E) : OnRole d F X Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg,fun e he=>hx e (hs he)⟩
theorem Ready.sub (h:Ready d E X A Y) (hs:F⊆E) : Ready d F X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg,fun e he=>hx e (hs he)⟩
theorem Ready.widen (h:Ready d E X A Y) (le:d≤k) : Ready k E X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg.trans le,hx⟩
theorem restrict (h:Record D n E role A Y) (hs:F⊆E) : Record D n F role A Y :=
  ⟨fun i=>(Finset.card_le_card (Finset.image_mono (role i) hs)).trans (h.size i),
   fun i j ne=>(h.pair i j ne).mono hs, fun i=>(h.slope i).mono hs,
   fun i j ne e he=>h.diff i j ne e (hs he),fun i j e he=>h.line i j e (hs he),
   fun i=>(h.thin i).sub (Finset.image_mono (role i) hs),
   fun i hi=>OnRole.sub (h.curve i hi) hs⟩
theorem fiber (h:Record D n E role A Y) (i:Fin 4) (T:Finset ℝ)
    (hs:F⊆E) (hx:∀e∈F,role i e∈T) : F.card≤n*T.card := by
  obtain ⟨j,hj⟩:=exists_ne i
  have h₁ : F.card ≤ ((E.image (role j)) ×ˢ T).card :=
    Finset.card_le_card_of_injOn (fun e=>(role j e,role i e))
      (fun e he=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hs he),hx e he⟩)
      ((h.pair j i hj).mono hs)
  rw [Finset.card_product] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ (h.size j))
theorem tangent (h:Record D n E role A Y) (i:Fin 4) (u:ℝ→ℝ)
    (hs:F⊆E) (hx:∀e∈F,u (role i e)=A e) : F.card≤n := by
  apply le_trans _ (h.size i)
  apply Finset.card_le_card_of_injOn (role i) (fun e he=>Finset.mem_image_of_mem _ (hs he))
  intro a ha b hb eq
  apply h.slope i (hs ha) (hs hb)
  exact Prod.ext (by change A a=A b;rw [←hx a ha,←hx b hb,eq]) eq
theorem keep {M:ℕ} (large:2*J*M≤n) (den:n^2≤J*E.card)
    (hs:E.card≤F.card+n*M) : n^2≤2*J*F.card := by
  have a:=Nat.mul_le_mul_left n large
  have b:=Nat.mul_le_mul_left J hs
  nlinarith only [a,b,den]
theorem remove_flat (d J:ℕ) : ∃N:ℕ,∀{ι:Type} {n D:ℕ} {E:Finset ι}
    {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}, N≤n → Record D n E role A Y →
    n^2≤J*E.card → ∀i:Fin 4,∀f:Poly, f≠0 → f.totalDegree≤d →
    (∀e∈E,Regular f (jet Y f (role i e))) →
    ∃F⊆E,n^2≤2*J*F.card ∧ Ready d F (role i) A Y := by
  obtain ⟨M,hM⟩:=bad_ordinates d
  refine ⟨2*J*(M+1),?_⟩
  intro ι n D E role A Y large h den i f nz deg reg
  obtain ⟨T,hT,flat⟩:=hM nz deg (h.thin i)
  let good :=fun e=>(jet Y f (role i e)).v ≠ 0 ∧ (jet Y f (role i e)).u ≠ A e
  let G:=E.filter good
  let B:=E.filter (fun e=>(jet Y f (role i e)).v=0)
  let C:=E.filter (fun e=>(jet Y f (role i e)).u=A e)
  have b:B.card≤n*M:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hT)
    apply fiber h i T (Finset.filter_subset _ _)
    intro e he
    obtain ⟨he₁,he₂⟩:=Finset.mem_filter.mp he
    exact flat _ (Finset.mem_image_of_mem _ he₁) (reg e he₁) he₂
  have c:C.card≤n := tangent h i (fun t=>(jet Y f t).u) (Finset.filter_subset _ _)
    (fun _ he=>(Finset.mem_filter.mp he).2)
  have cover:E⊆G∪(B∪C):=by
    intro e he
    simp only [G,B,C,good,Finset.mem_union,Finset.mem_filter,he,true_and]
    tauto
  have loss:E.card≤G.card+n*(M+1):=by
    have q:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have r:=Finset.card_union_le B C
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨G,Finset.filter_subset _ _,keep large den loss,f,nz,deg,?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp he
  exact ⟨reg e h₁,h₂⟩
theorem nonvertical (h:Record D n E role A Y)
    (den:n^2≤J*E.card) (large:J*d<n) (i:Fin 4)
    {f:Poly} (nz:f≠0) (deg:f.totalDegree≤d)
    (hit:∀e∈E,ev f (role i e) (Y (role i e))=0) :
    pderiv true f≠0 := by
  intro flat'
  have e : ∃x y:ℝ,ev f x y≠0 := by_contra (fun h=>nz (vanish (by simpa using h)))
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨T,ht',hz⟩:=zeroes (horizontal deg t) ⟨x,ht⟩
  have h₁:E.card≤n*T.card:=fiber h i T (Finset.Subset.refl _) (by
    intro e he
    exact hz _ ((CapGridPoly101.flat flat' _ t _).trans (hit e he)))
  have h₂:=Nat.mul_le_mul_left J (h₁.trans (Nat.mul_le_mul_left n ht'))
  have h₃:=Nat.mul_lt_mul_of_pos_left large (show 0<n by omega)
  nlinarith only [den,h₂,h₃]
theorem regularize (d J:ℕ) : ∃K N:ℕ,0<K ∧ ∀{ι:Type} {n D:ℕ} {E:Finset ι}
    {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}, N≤n → Record D n E role A Y →
    n^2≤J*E.card → ∀i:Fin 4,OnRole d E (role i) Y →
    ∃F⊆E,n^2≤K*F.card ∧ Ready d F (role i) A Y := by
  induction d generalizing J with
  | zero =>
    refine ⟨1,1,by decide,?_⟩
    intro ι n D E role A Y large h den i onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=0) (by rw [Nat.mul_zero];omega) i nz deg hit
    exfalso
    apply hv
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg),pderiv_C]
  | succ d ih =>
    obtain ⟨K,N,hK,prior⟩:=ih (2*J)
    obtain ⟨L,finish⟩:=remove_flat (d+1) (2*J)
    refine ⟨K+2*(2*J),N+L+J*(d+1)+1,by omega,?_⟩
    intro ι n D E role A Y large h den i onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=d+1) (by omega) i nz deg hit
    let fail:=fun e=>ev (pderiv true f) (role i e) (Y (role i e))=0
    let B:=E.filter fail
    let G:=E.filter (fun e=>¬ fail e)
    have tot:B.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    by_cases bad:n^2≤2*J*B.card
    · have hs:B⊆E:=Finset.filter_subset _ _
      have hr:OnRole d B (role i) Y:=
        ⟨pderiv true f,hv,lower deg true,fun _ he=>(Finset.mem_filter.mp he).2⟩
      obtain ⟨F,sub,w,t⟩:=prior (by omega : N≤n) (restrict h hs) bad i hr
      exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t.widen (by omega)⟩
    have good:n^2≤2*J*G.card:=by rw [←tot] at den;nlinarith only [den,bad]
    have hs:G⊆E:=Finset.filter_subset _ _
    have hr:∀e∈G,Regular f (jet Y f (role i e)):=fun e he=>
      regular (hit e (hs he)) (Finset.mem_filter.mp he).2
    obtain ⟨F,sub,w,t⟩:=finish (by omega : L≤n) (restrict h hs) good i f nz deg hr
    exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t⟩
end
end CapCurveRegular101
end

/- CapWeb101 -/
section
namespace CapWeb101
open CapImplicit101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {δ : Derivation K F F} {x z p : Jet F} {m b : F}
def t (m:F) (x:Jet F) := (x.u-m)⁻¹
def s (m:F) (x:Jet F) := -x.v * t m x ^ 3
def R (m:F) (x z p:Jet F) :=
  ((z.x-x.x)*t m z)/((p.x-x.x)*t m p)
def A (m:F) (i z:Jet F) := (1-t m i/t m z)/(z.x-i.x)
def H (m:F) (x z p:Jet F) := A m x z + A m p z + s m z/t m z^2
def S (m:F) (x z p:Jet F) := s m x+s m z+s m p
structure Hit (m b:F) (j:Jet F) : Prop where
  point : j.y=m*j.x+b
  trans : j.u≠m
structure Triple (m b:F) (x z p:Jet F) : Prop where
  left : Hit m b x
  middle : Hit m b z
  right : Hit m b p
  zx : z.x≠x.x
  px : p.x≠x.x
  zp : z.x≠p.x
theorem Hit.nz (h:Hit m b x) : t m x≠0 := inv_ne_zero (sub_ne_zero.mpr h.trans)
theorem Hit.vel (h:Hit m b x) (a:Travels δ x) :
    δ x.x = t m x * (x.x*δ m+δ b) := by
  have e:=congrArg δ h.point
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,a.1] at e
  unfold t
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.trans)
  rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr h.trans)]
  linear_combination e
theorem Hit.offset (h:Hit m b x) (a:Travels δ x) (d:δ x.x=0) :
    δ b= -x.x * δ m := by
  have e:=congrArg δ h.point
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,a.1,d] at e
  linear_combination -e
theorem Hit.axis (h:Hit m b z) (a:Travels δ z)
    (hx:Hit m b x) (ax:Travels δ x) (dx:δ x.x=0) :
    δ z.x=(z.x-x.x)*t m z*δ m := by
  rw [h.vel a,hx.offset ax dx];ring
theorem Hit.speed (h:Hit m b z) (a:Travels δ z)
    (hx:Hit m b x) (ax:Travels δ x) (dx:δ x.x=0) :
    δ (t m z) = (t m z^2 + (z.x-x.x)*s m z)*δ m := by
  change δ (z.u-m)⁻¹=_
  rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,a.2.1,h.axis a hx ax dx]
  unfold s t
  ring
theorem Triple.nz (h:Triple m b x z p) : R m x z p≠0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.zx) h.middle.nz)
    (mul_ne_zero (sub_ne_zero.mpr h.px) h.right.nz)
theorem Triple.ratio (h:Triple m b x z p) (a:Travels δ x) (c:Travels δ z)
    (e:Travels δ p) (d:δ x.x=0) : δ z.x = R m x z p * δ p.x := by
  rw [h.middle.axis c h.left a d,h.right.axis e h.left a d,R,←mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr h.px) h.right.nz)]
def ld (δ:Derivation K F F) (x:F) := δ x/x
theorem ld_mul {u v:F} (hu:u≠0) (hv:v≠0) :
    ld δ (u*v)=ld δ u + ld δ v := by
  rw [ld,ld,ld,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring
theorem ld_div {u v:F} (hu:u≠0) (hv:v≠0) :
    ld δ (u/v)=ld δ u - ld δ v := by
  rw [ld,ld,ld,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp
theorem Triple.logratio (h:Triple m b x z p) (a:Travels δ x) (c:Travels δ z)
    (e:Travels δ p) (d:δ p.x=0) : ld δ (R m x z p) = H m x z p * δ z.x := by
  have nzx := sub_ne_zero.mpr h.zx
  have npx := sub_ne_zero.mpr h.px
  have nzp := sub_ne_zero.mpr h.zp
  have nt:=h.middle.nz
  have np:=h.right.nz
  rw [R,ld_div (mul_ne_zero nzx nt) (mul_ne_zero npx np),ld_mul nzx nt,ld_mul npx np]
  unfold ld H A
  rw [map_sub,map_sub,h.middle.speed c h.right e d,h.right.speed e h.right e d,
    d,h.middle.axis c h.right e d,h.left.axis a h.right e d]
  field_simp
  ring
theorem Hit.derA (i:Hit m b x) (j:Hit m b z)
    (a:Travels δ x) (c:Travels δ z) (h:z.x≠x.x) (d:δ z.x=0) :
    δ (A m x z)=s m x/t m z*δ m := by
  have nzx := sub_ne_zero.mpr h
  have nt:=j.nz
  rw [A,Derivation.leibniz_div,map_sub,map_sub,Derivation.leibniz_div,
    i.speed a j c d,j.speed c j c d,d,i.axis a j c d]
  simp only [Derivation.map_one_eq_zero,smul_eq_mul]
  field_simp
  ring
theorem Hit.derS (j:Hit m b z) (c:Travels δ z) (d:δ z.x=0) :
    δ (s m z/t m z^2)=s m z/t m z*δ m := by
  have nt:=j.nz
  have e : s m z/t m z^2 = -z.v*t m z := by
    rw [s];field_simp
  rw [e,Derivation.leibniz,map_neg,c.2.2 d,j.speed c j c d,smul_eq_mul,smul_eq_mul,s]
  field_simp
  ring
theorem Triple.web (h:Triple m b x z p) (a:Travels δ x) (c:Travels δ z)
    (e:Travels δ p) (d:δ z.x=0) : δ (H m x z p) = S m x z p/t m z*δ m := by
  rw [H,map_add,map_add,h.left.derA h.middle a c h.zx d,
    h.right.derA h.middle e c h.zp d,h.middle.derS c d,S]
  ring
end
end CapWeb101
end

/- CapShapes101 -/
section
namespace CapShapes101
open CapImplicit101 CapFlex101 CapWeb101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
variable {α β : Type} {d : ℕ} {u : Ultrafilter β} {a : β→α}
structure Curves (d:ℕ) where
  l : Poly
  m : Poly
  r : Poly
  dl : l.totalDegree≤d
  dm : m.totalDegree≤d
  dr : r.totalDegree≤d
structure Mark (d:ℕ) where
  C : Curves d
  x : Jet ℝ
  z : Jet ℝ
  p : Jet ℝ
  m : ℝ
  b : ℝ
  hx : Regular C.l x
  hz : Regular C.m z
  hp : Regular C.r p
  tri : Triple m b x z p
namespace Mark
def ratio (w:Mark d) := R w.m w.x w.z w.p
def test (w:Mark d) := H w.m w.x w.z w.p
def sum (w:Mark d) := S w.m w.x w.z w.p
def X (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).x)
def Z (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).z)
def P (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).p)
def M (u:Ultrafilter β) (w:β→Mark d) := g u (fun b=>(w b).m)
def B (u:Ultrafilter β) (w:β→Mark d) := g u (fun b=>(w b).b)
theorem limit_hit (m c:β→ℝ) (r:β→Jet ℝ) (h:∀b,Hit (m b) (c b) (r b)) :
    Hit (g u m) (g u c) (liftJet u r) :=
  ⟨same (u:=u) (fun b=>(h b).point),diff (u:=u) (fun b=>(h b).trans)⟩
theorem triple (w:β→Mark d) :
    Triple (M u w) (B u w) (X u w) (Z u w) (P u w) :=
  ⟨limit_hit _ _ _ (fun b=>(w b).tri.left),limit_hit _ _ _ (fun b=>(w b).tri.middle),
    limit_hit _ _ _ (fun b=>(w b).tri.right),diff (u:=u) (fun b=>(w b).tri.zx),
    diff (u:=u) (fun b=>(w b).tri.px),diff (u:=u) (fun b=>(w b).tri.zp)⟩
theorem motion (δ:Motion u a) (w:β→Mark d) (f:α→Curves d)
    (hf:∀b,(w b).C=f (a b)) :
    Travels δ (X u w) ∧ Travels δ (Z u w) ∧ Travels δ (P u w) := by
  refine ⟨travels δ _ (fun i=>(f i).l) (fun i=>(f i).dl) ?_,
    travels δ _ (fun i=>(f i).m) (fun i=>(f i).dm) ?_,
    travels δ _ (fun i=>(f i).r) (fun i=>(f i).dr) ?_⟩
  · intro b
    rw [←hf]
    exact (w b).hx
  · intro b
    rw [←hf]
    exact (w b).hz
  · intro b
    rw [←hf]
    exact (w b).hp
theorem h_eq (w:β→Mark d) :
    H (M u w) (X u w) (Z u w) (P u w) = g u (fun b=>(w b).test) := rfl
theorem s_eq (w:β→Mark d) :
    S (M u w) (X u w) (Z u w) (P u w) = g u (fun b=>(w b).sum) := rfl
end Mark
open Mark
def Bad (d:ℕ) := {w:Mark d // w.sum ≠ 0}
def observation (w:Bad d) := (w.val.C,w.val.z.x,w.val.test)
theorem tangent_limit (d:ℕ) : Bounded (@observation d) (fun w=>w.val.p.x) := by
  apply bound
  intro U δ dp
  let w := fun b:Bad d=>b.val
  have h := triple (u:=U) w
  obtain ⟨a,c,e⟩:=motion δ w Prod.fst (fun _=>rfl)
  have dz : δ (Z U w).x=0 :=
    fixed U observation δ (fun y=>y.2.1)
  have dh : δ (H (M U w) (X U w) (Z U w) (P U w))=0 := by
    rw [h_eq]
    exact fixed U observation δ (fun y=>y.2.2)
  have nz : S (M U w) (X U w) (Z U w) (P U w) ≠ 0 := by
    rw [s_eq]
    exact diff (u:=U) (s:=fun _=>0) (fun b:Bad d=>b.property)
  rw [h.web a c e dz] at dh
  have dm := (mul_eq_zero.mp dh).resolve_left (div_ne_zero nz h.middle.nz)
  change δ (P U w).x=1 at dp
  rw [h.right.axis e h.middle c dz,dm,mul_zero] at dp
  exact zero_ne_one dp
structure Pair (d:ℕ) where
  left : Mark d
  right : Mark d
  eq : left.C=right.C
  same : left.z.x=right.z.x
namespace Pair
def rate (w:Pair d) := w.left.ratio/w.right.ratio
def ends (w:Pair d) := (w.left.x.x,w.right.x.x)
def cost (w:Pair d) := (w.left.C,w.left.p.x,w.right.p.x,w.rate)
theorem fixed_z (w:β→Pair d) :
    (Z u (fun b=>(w b).left)).x=(Z u (fun b=>(w b).right)).x :=
  CapImplicit101.same (u:=u) (fun b=>(w b).same)
theorem moved (δ:Motion u a) (w:β→Pair d) (f:α→Curves d)
    (hf:∀b,(w b).left.C=f (a b))
    (hx:δ (g u (fun b=>(w b).left.x.x))=0)
    (hy:δ (g u (fun b=>(w b).right.x.x))=0)
    (hp:δ (g u (fun b=>(w b).left.p.x))=1) :
    δ (g u (fun b=>(w b).right.p.x)) = g u (fun b=>(w b).rate) := by
  let l := fun b=>(w b).left
  let r := fun b=>(w b).right
  obtain ⟨x,z,p⟩ := motion δ l f hf
  obtain ⟨y,t,q⟩ := motion δ r f (fun b=>(w b).eq.symm.trans (hf b))
  have e:=congrArg δ (fixed_z (u:=u) w)
  change δ (Z u l).x=δ (Z u r).x at e
  rw [(triple l).ratio x z p hx,(triple r).ratio y t q hy] at e
  change δ (P u l).x=1 at hp
  rw [hp,mul_one,mul_comm] at e
  change δ (P u r).x = R (M u l) (X u l) (Z u l) (P u l) /
    R (M u r) (X u r) (Z u r) (P u r)
  exact (eq_div_iff (triple r).nz).mpr e.symm
end Pair
def Off (d:ℕ) := {w:Pair d // w.left.test≠w.right.test}
theorem position_limit (d:ℕ) :
    Bounded (fun b:Off d=>b.val.cost) (fun b=>b.val.left.z.x) := by
  apply bound
  intro U δ dz
  let w := fun b:Off d=>b.val
  let a := fun b:Off d=>(w b).cost
  let l := fun b:Off d=>(w b).left
  let r := fun b:Off d=>(w b).right
  obtain ⟨x,z,p⟩ := motion δ l Prod.fst (fun _=>rfl)
  obtain ⟨y,t,q⟩ := motion δ r Prod.fst (fun b=>(w b).eq.symm)
  have dl : δ (P U l).x=0 := fixed U a δ (fun v=>v.2.1)
  have dr : δ (P U r).x=0 := fixed U a δ (fun v=>v.2.2.1)
  have de : δ (R (M U l) (X U l) (Z U l) (P U l) /
      R (M U r) (X U r) (Z U r) (P U r))=0 :=
    fixed U a δ (fun v=>v.2.2.2)
  have hl:=triple (u:=U) l
  have hr:=triple (u:=U) r
  have e:=ld_div (δ:=δ) hl.nz hr.nz
  rw [ld,de,zero_div,hl.logratio x z p dl,hr.logratio y t q dr] at e
  have ez : (Z U l).x=(Z U r).x := Pair.fixed_z w
  change δ (Z U l).x=1 at dz
  rw [←ez,dz,mul_one,mul_one] at e
  have ne : H (M U l) (X U l) (Z U l) (P U l) ≠ H (M U r) (X U r) (Z U r) (P U r) := by
    rw [h_eq,h_eq]
    exact diff (u:=U) (fun b:Off d=>b.property)
  exact ne (sub_eq_zero.mp e.symm)
structure Unequal (d:ℕ) where
  t : Pair d
  r : Pair d
  eq : t.left.C=r.left.C
  sameP : t.left.p.x=r.left.p.x
  sameQ : t.right.p.x=r.right.p.x
  ne : t.rate≠r.rate
def data (w:Unequal d) := (w.t.left.C,w.t.ends,w.r.ends)
theorem row_limit (d:ℕ) : Bounded (@data d) (fun w=>w.t.left.p.x) := by
  apply bound
  intro U δ dp
  have left := Pair.moved δ Unequal.t Prod.fst (fun _=>rfl)
    (fixed U data δ (fun w=>w.2.1.1)) (fixed U data δ (fun w=>w.2.1.2)) dp
  have e : g U (fun w:Unequal d=>w.t.left.p.x)=g U (fun w=>w.r.left.p.x) :=
    same (fun w=>w.sameP)
  rw [e] at dp
  have right := Pair.moved δ Unequal.r Prod.fst (fun w=>w.eq.symm)
    (fixed U data δ (fun w=>w.2.2.1)) (fixed U data δ (fun w=>w.2.2.2)) dp
  have eq : g U (fun w:Unequal d=>w.t.right.p.x)=g U (fun w=>w.r.right.p.x) :=
    same (fun w=>w.sameQ)
  exact diff (u:=U) (fun w:Unequal d=>w.ne) (left.symm.trans ((congrArg δ eq).trans right))
end
end CapShapes101
end

/- CapWitness101 -/
section
namespace CapWitness101
open CapImplicit101 CapGridData101 CapShapes101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α β γ ι : Type} {s:Finset ι} {f:ι→α} {g:ι→β} {n m k L:ℕ}
def Small (s:Finset ι) (f:ι→α) (n:ℕ) :=
  ∃T:Finset α,T.card≤n ∧ ∀i∈s,f i∈T
namespace Small
theorem result (h:Small s f n) (hi:Set.InjOn f s) : s.card≤n := by
  obtain ⟨T,hT,hf⟩ := h
  exact (Finset.card_le_card_of_injOn f (fun _ hx=>hf _ hx) hi).trans hT
theorem prod (h:Small s f n) (k:Small s g m) :
    Small s (fun i=>(f i,g i)) (n*m) := by
  obtain ⟨T,hT,hf⟩:=h
  obtain ⟨U,hU,hg⟩:=k
  exact ⟨T×ˢU,by rw [Finset.card_product]; exact Nat.mul_le_mul hT hU,
    fun i hi=>Finset.mem_product.mpr ⟨hf i hi,hg i hi⟩⟩
theorem push (h:Small s f n) (g:ι→β)
    (k:∀a:α,∃U:Finset β,U.card≤ m ∧ ∀i∈s,f i=a→ g i∈U) :
    Small s (fun i=>(f i,g i)) (n*m) := by
  obtain ⟨T,hT,hf⟩:=h
  choose u hu hv using k
  refine ⟨T.biUnion (fun a=>(u a).image (Prod.mk a)),?_,?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _∈T,m := Finset.sum_le_sum fun a _=>Finset.card_image_le.trans (hu a)
      _ = T.card*m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hT
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨f i,hf i hi,Finset.mem_image_of_mem _ (hv _ i hi rfl)⟩
end Small
variable {D J b K : ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ} {R S:Finset (ι×ι)} {U V:ℝ→Finset ℝ} {B:(ι×ι)→Fin L→ι×ι}
def ends (X:ι→ℝ) (r:ι×ι) := (X r.1,X r.2)
def key (X:ι→ℝ) (B:(ι×ι)→Fin L→ι×ι) (r:ι×ι) :=
  (ends X r,fun i=>ends X (B r i))
variable (h: Input D J n E X Z P A Y) (g₀:Output L b K n E X Z P R U V B)
include h g₀ in
theorem keys (hs:S⊆R) :
    Small S (key X B) (n*n*((b*b)^L)) := by
  have h₀ : Small S (ends X) (n*n) :=
    Small.prod (s:=S) (f:=fun r=>X r.1) (g:=fun r=>X r.2)
      ⟨E.image X,h.nx,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).1⟩
      ⟨E.image X,h.nx,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).2.1⟩
  apply h₀.push (fun r i=>ends X (B r i))
  intro a
  let T := U a.1 ×ˢ U a.2
  refine ⟨Fintype.piFinset (fun _:Fin L=>T),?_,?_⟩
  · rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rw [Finset.card_product]
    exact Nat.mul_le_mul (g₀.sizeU _) (g₀.sizeU _)
  intro r hr he
  subst a
  apply Fintype.mem_piFinset.mpr
  intro i
  have l:=g₀.near r (hs hr) i
  exact Finset.mem_product.mpr ⟨l.1,l.2.1⟩
include h g₀ in
theorem decoder (hL:0<L) (hs:S⊆R) :
    Set.InjOn (fun r=>(key X B r,P r.1)) S := by
  rintro r hr t ht hrt
  obtain ⟨⟨e₁,e₂⟩,hp⟩ := (Prod.mk.inj hrt).imp_left Prod.mk.inj
  have hf := g₀.path (hs hr)
  have hg := g₀.path (hs ht)
  have e₃ : X r.1=X t.1 := (Prod.mk.inj e₁).1
  have e := h.xp hf.1 hg.1 (Prod.ext e₃ hp)
  let i : Fin L := ⟨0,hL⟩
  have hi:=g₀.valid r (hs hr) i
  have hj:=g₀.valid t (hs ht) i
  have ct:=g₀.centers t (hs ht) i
  have cr:=g₀.centers r (hs hr) i
  have keyeq : ends X (B r i) = ends X (B t i) := congrFun e₂ i
  have eA := h.xp hi.1 hj.1 (Prod.ext (Prod.mk.inj keyeq).1 (cr.1.trans (hp.trans ct.1.symm)))
  have eB := h.xz hi.2.1 hj.2.1 (Prod.ext (Prod.mk.inj keyeq).2
      (hi.2.2.2.symm.trans ((congrArg Z eA).trans hj.2.2.2)))
  exact Prod.ext e (h.zp hf.2.1 hg.2.1 (Prod.ext
    (hf.2.2.2.symm.trans ((congrArg Z e).trans hg.2.2.2))
    (cr.2.symm.trans ((congrArg P eB).trans ct.2))))
include h g₀ in
theorem endpoint_budget (hL:0<L) (hs:S⊆R)
    (hc:∀ a:(ℝ×ℝ)×(Fin L→ℝ×ℝ),∃T:Finset ℝ,T.card≤k ∧
      ∀r∈S,key X B r=a→P r.1∈T) :
    S.card≤n*n*((b*b)^L)*k := by
  exact ((keys h g₀ hs).push (fun r=>P r.1) hc).result (decoder h g₀ hL hs)
include h g₀ in
theorem via_middle (hs:S⊆R) (W:(ι×ι)→ℝ)
    (hw:∀r∈S,W r∈E.image Z)
    (hv:∀r∈S,Z r.1∈V (W r))
    (hc:∀z q:ℝ,∃T:Finset ℝ,T.card≤k ∧
      ∀r∈S,W r=z→P r.2=q→P r.1∈T) :
    S.card≤n*n*k*b := by
  have h₀ : Small S (fun r=>(W r,P r.2)) (n*n) :=
    Small.prod (s:=S) (f:=W) (g:=fun r=>P r.2)
      ⟨E.image Z,h.nz,hw⟩
      ⟨E.image P,h.np,fun _ hr=>Finset.mem_image_of_mem _ (g₀.path (hs hr)).2.1⟩
  have h₁ : Small S (fun r=>((W r,P r.2),P r.1)) (n*n*k) := by
    apply h₀.push (fun r=>P r.1)
    rintro ⟨z,q⟩
    obtain ⟨T,ht,hT⟩:=hc z q
    exact ⟨T,ht,fun r hr e=>hT r hr (Prod.mk.inj e).1 (Prod.mk.inj e).2⟩
  have h₂ := h₁.push (m:=b) (fun r=>Z r.1) (by
    rintro ⟨⟨z,q⟩,p⟩
    refine ⟨V z,g₀.sizeV _,?_⟩
    intro r hr eq
    have e : W r=z := (Prod.mk.inj (Prod.mk.inj eq).1).1
    rw [←e];exact hv r hr)
  apply h₂.result
  intro r hr t ht eq
  have a:=g₀.path (hs hr)
  have c:=g₀.path (hs ht)
  obtain ⟨more,zz⟩:=Prod.mk.inj eq
  obtain ⟨k₁,pp⟩:=Prod.mk.inj more
  have qq:=(Prod.mk.inj k₁).2
  exact Prod.ext (h.zp a.1 c.1 (Prod.ext zz pp))
    (h.zp a.2.1 c.2.1 (Prod.ext (a.2.2.2.symm.trans (zz.trans c.2.2.2)) qq))
end
end CapWitness101
end

/- CapWebCount101 -/
section
namespace CapWebCount101
open CapImplicit101 CapGridData101 CapShapes101 CapWitness101 CapFlex101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι : Type} {D J n L b K d k : ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ} {R S:Finset (ι×ι)} {U V:ℝ→Finset ℝ} {B:(ι×ι)→Fin L→ι×ι}
structure Panel (d:ℕ) (E:Finset ι) (X Z P:ι→ℝ) where
  c : Curves d
  m : ι → Mark d
  c₀ : ∀ i∈E,(m i).C=c
  x : ∀ i∈E,(m i).x.x=X i
  z : ∀ i∈E,(m i).z.x=Z i
  p : ∀ i∈E,(m i).p.x=P i
  bad : ∀ i∈E,(m i).sum≠0
variable (h: Input D J n E X Z P A Y) (o:Output L b K n E X Z P R U V B) (w:Panel d E X Z P)
def rate (w:Panel d E X Z P) (r:ι×ι) :=
  (w.m r.1).ratio / (w.m r.2).ratio
def split (w:Panel d E X Z P) (B:(ι×ι)→Fin L→ι×ι) (r:ι×ι) :=
  ∃ i j, rate w (B r i) ≠ rate w (B r j)
def link (w:Panel d E X Z P) (r:ι×ι) (hr:Path E Z r) : Pair d :=
  ⟨w.m r.1,w.m r.2,(w.c₀ _ hr.1).trans (w.c₀ _ hr.2.1).symm,
    (w.z _ hr.1).trans (hr.2.2.2.trans (w.z _ hr.2.1).symm)⟩
include h o in
theorem split_budget (hL:0<L) (hs:S⊆R) (ht:∀r∈S,split w B r)
    (rows:∀a:Curves d × (ℝ×ℝ) × (ℝ×ℝ),∃T:Finset ℝ,T.card≤k ∧
      ∀t:Unequal d,data t=a→t.t.left.p.x∈T) :
    S.card ≤ n*n*((b*b)^L)*((L*L)*k) := by
  apply endpoint_budget h o hL hs
  intro y
  choose T hT ht₀ using rows
  let R₀ := fun i:Fin L×Fin L=>T (w.c,y.2 i.1,y.2 i.2)
  refine ⟨Finset.univ.biUnion R₀,?_,?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i:Fin L × Fin L,k := Finset.sum_le_sum fun _ _=>hT _
      _ = _ := by simp
  intro r hr e
  subst y
  obtain ⟨i,j,hne⟩:=ht r hr
  have hi := o.valid r (hs hr) i
  have hj := o.valid r (hs hr) j
  have ci := o.centers r (hs hr) i
  have cj := o.centers r (hs hr) j
  let v : Unequal d := ⟨link w _ hi,link w _ hj,
    (w.c₀ _ hi.1).trans (w.c₀ _ hj.1).symm,
    ((w.p _ hi.1).trans ci.1).trans ((w.p _ hj.1).trans cj.1).symm,
    ((w.p _ hi.2.1).trans ci.2).trans ((w.p _ hj.2.1).trans cj.2).symm,hne⟩
  have ed : data v = (w.c,ends X (B r i),ends X (B r j)) := by
    simp only [data,v,Pair.ends,link,ends,w.c₀ _ hi.1,w.x _ hi.1,w.x _ hi.2.1,
      w.x _ hj.1,w.x _ hj.2.1]
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _,?_⟩
  have hm := ht₀ _ v ed
  have ep : v.t.left.p.x=P r.1 := (w.p _ hi.1).trans ci.1
  rw [ep] at hm
  exact hm
include o in
theorem compatible {r:ι×ι} (hr:r∈R) (ht:¬split w B r) (hL:k<L)
    (positions:∀a:Curves d × ℝ × ℝ × ℝ,∃T:Finset ℝ,T.card≤k ∧
      ∀t:Off d,t.val.cost=a→t.val.left.z.x∈T) :
    ∃i:Fin L,(w.m (B r i).1).test=(w.m (B r i).2).test := by
  by_contra! hn
  let i₀ : Fin L := ⟨0,by omega⟩
  obtain ⟨T,t,bound⟩:=positions (w.c,P r.1,P r.2,rate w (B r i₀))
  have cover : ∀i:Fin L,Z (B r i).1∈T := by
    intro i
    have hi:=o.valid r hr i
    have hc:=o.centers r hr i
    let v : Off d := ⟨link w _ hi,hn i⟩
    have he : rate w (B r i)=rate w (B r i₀) := by_contra fun h'=>ht ⟨i,i₀,h'⟩
    have hv := bound v (Prod.ext (w.c₀ _ hi.1) (Prod.ext ((w.p _ hi.1).trans hc.1)
      (Prod.ext ((w.p _ hi.2.1).trans hc.2) he)))
    rw [show v.val.left.z.x=Z (B r i).1 from w.z _ hi.1] at hv
    exact hv
  have l:=Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=T)
    (fun i:Fin L=>Z (B r i).1) (fun i _=>cover i) (o.distinct r hr).injOn
  rw [Finset.card_univ,Fintype.card_fin] at l
  exact (not_le.mpr hL) (l.trans t)
include h o in
theorem common_budget (hL:0<L) (hs:S⊆R)
    (ht:∀r∈S,∃i:Fin L,(w.m (B r i).1).test=(w.m (B r i).2).test)
    (wcap:∀a:Curves d × ℝ × ℝ,∃T:Finset ℝ,T.card≤k ∧
      ∀t:Bad d,observation t=a→t.val.p.x∈T) :
    S.card≤n*n*k*b := by
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  choose! i hi using ht
  let t := fun r => B r (i r)
  have v : ∀r∈S,Path E Z (t r) := fun r hr=>o.valid r (hs hr) (i r)
  apply via_middle h o hs (fun r=>Z (t r).1)
  · exact fun r hr=>Finset.mem_image_of_mem _ (v r hr).1
  · exact fun r hr=>o.symV (o.near r (hs hr) (i r)).2.2
  intro z q
  by_cases ha: ∃ r∈S,Z (t r).1=z ∧ P r.2=q
  · obtain ⟨r,hr,hz,hq⟩:=ha
    let y := (t r).2
    obtain ⟨T,ht,bound⟩:=wcap (w.c,z,(w.m y).test)
    refine ⟨T,ht,?_⟩
    intro f hf hz' hq'
    have u := v f hf
    have c : P (t f).1=P f.1 ∧ P (t f).2=P f.2 := o.centers f (hs hf) (i f)
    have e : (t f).2=y :=
      h.zp u.2.1 (v r hr).2.1 (Prod.ext
        (u.2.2.2.symm.trans (hz'.trans (hz.symm.trans (v r hr).2.2.2)))
        ((c.2.trans hq').trans (((o.centers r (hs hr) (i r)).2.trans hq).symm)))
    have linkeq : (w.m (t f).1).test=(w.m y).test :=
      (hi f hf).trans (congrArg (fun a=>(w.m a).test) e)
    let data : Bad d := ⟨w.m (t f).1,w.bad _ u.1⟩
    have mem := bound data (Prod.ext (w.c₀ _ u.1)
      (Prod.ext ((w.z _ u.1).trans hz') linkeq))
    rw [show data.val.p.x=P f.1 from (w.p _ u.1).trans c.1] at mem
    exact mem
  exact ⟨∅,by simp,fun r hr hu hv=>(ha ⟨r,hr,hu,hv⟩).elim⟩
def Grids := ∀D J L:ℕ,0<J → Grid D J L
theorem web_count (grid:Grids) (d J:ℕ) (hj:0<J) :
    ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Input d J n E X Z P A Y → Panel d E X Z P → False := by
  obtain ⟨r₀,rows⟩:=row_limit d
  obtain ⟨p₀,positions⟩:=position_limit d
  obtain ⟨t₀,tests⟩:=tangent_limit d
  let L := p₀+1
  obtain ⟨b,K,N,_,_,hn,solve⟩:=grid d J L hj
  let c := (b*b)^L*((L*L)*r₀) + t₀*b
  refine ⟨max N (K*c+1),?_⟩
  intro ι n E X Z P A Y hN h w
  obtain ⟨lo,hi⟩:=max_le_iff.mp hN
  obtain ⟨R,U,V,B,o⟩:=solve lo h
  let T := fun r=>split w B r
  have one:=split_budget h o w (Nat.zero_lt_succ p₀) (Finset.filter_subset T R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) rows
  have two:=common_budget h o w (Nat.zero_lt_succ p₀)
    (Finset.filter_subset (fun r=>¬T r) R)
    (fun _ hr=>compatible o w (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hr).2 (Nat.lt_succ_self p₀) positions) tests
  have both:=Nat.add_le_add one two
  rw [Finset.card_filter_add_card_filter_not] at both
  have hb : R.card≤n^2*c := both.trans (by unfold c; exact le_of_eq (by ring))
  have pos := hn.trans_le lo
  have lt : n^2*(K*c)<n^2*n :=
    Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos pos)
  apply (not_le.mpr lt)
  calc
    _ = n^3 := by ring
    _ ≤ K*R.card := o.dense
    _ ≤ K*(n^2*c) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring
end
end CapWebCount101
end

/- CapRay101 -/
section
namespace CapRay101
open CapImplicit101 CapConic101 CapFlex101 Filter
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {β K F:Type} [Field K] [Field F] [Algebra K F] {D:Derivation K F F} {p q x y m:F} {z:Jet F}
structure Ray (p q x y m:F) (z:Jet F) : Prop where
  ne : p≠x
  nz : z.x≠x
  far : z.x≠p
  slope : q-y=m*(p-x)
  mid : z.y-y=m*(z.x-x)
  transverse : z.u≠m
theorem Ray.base (h:Ray p q x y m z) : z.y-q=m*(z.x-p) := by
  linear_combination h.mid - h.slope
theorem Ray.motion (h:Ray p q x y m z) (hz:Travels D z)
    (dx:D x=0) (dy:D y=0) : D q=m*D p ↔ D z.x=0 := by
  have e:=congrArg D h.slope
  have f:=congrArg D h.mid
  rw [map_sub,Derivation.leibniz,map_sub,dx,dy,smul_eq_mul,smul_eq_mul] at e
  rw [map_sub,Derivation.leibniz,map_sub,dx,dy,smul_eq_mul,smul_eq_mul,hz.1] at f
  constructor
  · intro g
    have dm : D m=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
      linear_combination g - e
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.transverse)
    rw [dm] at f
    linear_combination f
  intro g
  have dm : D m=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.nz)
    rw [g] at f
    linear_combination -f
  rw [dm] at e
  linear_combination e
def coefficients (p q r s A B C W:F) : Six F :=
  ![p*C*r+q*W*r-p*A*s-q*B*s,
    -C*r-p*C-q*W+A*s,
    -W*r+p*A+q*B+B*s,
    C,W-A,-B]
theorem expansion (p q r s A B C W a b:F) :
    form (coefficients p q r s A B C W) a b =
      ((a-p)*C+(b-q)*W)*(a-r)-((a-p)*A+(b-q)*B)*(b-s) := by
  simp [coefficients,form]
  ring
theorem scalar {r s A B C W:F} (ne:p≠r) (h:coefficients p q r s A B C W=0) :
    B=0 ∧ W=0 := by
  have eb : -B=0 := congrFun h 5
  have ew : W-A=0 := congrFun h 4
  have ex : -W*r+p*A+q*B+B*s=0 := congrFun h 2
  refine ⟨neg_eq_zero.mp eb,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination ex + p*ew + (q+s)*eb
abbrev I := Fin 69
def Rigid (p q:F) (z:I→Jet F) :=
  ∀c:Six F,form c p q=0→(∀i,form c (z i).x (z i).y=0)→c=0
theorem no_two {r s:F} {m n:I→F} (z:I→Jet F) (ne:p≠r)
    (h:Rigid p q z)
    (left:∀i,(z i).y-q=m i*((z i).x-p))
    (right:∀i,(z i).y-s=n i*((z i).x-r))
    (agree:∀ (δ:Derivation K F F) (i:I),δ q=m i*δ p ↔ δ s=n i*δ r)
    (d e:Derivation K F F) (dx:d p=1) (dy:d q=0) (ex:e p=0) (ey:e q=1) :
    False := by
  let c:=coefficients p q r s (d r) (e r) (d s) (e s)
  have hp : form c p q=0 := by rw [expansion];ring
  have hz (i:I) : form c (z i).x (z i).y=0 := by
    have a := (agree (d + m i • e) i).mp (by simp [dx,dy,ex,ey])
    simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul] at a
    rw [expansion,left,right]
    linear_combination ((z i).x-p)*((z i).x-r)*a
  obtain ⟨er,es⟩:=scalar ne (h c hp hz)
  have k := (agree e 0).mpr (by rw [er,es,mul_zero])
  rw [ey,ex,mul_zero] at k
  exact one_ne_zero k
theorem ray_lift {u:Ultrafilter β} {p q x y m:β→ℝ} {z:β→Jet ℝ}
    (h:∀b,Ray (p b) (q b) (x b) (y b) (m b) (z b)) :
    Ray (g u p) (g u q) (g u x) (g u y) (g u m) (liftJet u z) :=
  ⟨diff (u:=u) (fun b=>(h b).ne),diff (u:=u) (fun b=>(h b).nz),
    diff (u:=u) (fun b=>(h b).far),same (u:=u) (fun b=>(h b).slope),
    same (u:=u) (fun b=>(h b).mid),diff (u:=u) (fun b=>(h b).transverse)⟩
theorem rigid_lift {u:Ultrafilter β} {p q:β→ℝ} {z:β→I→Jet ℝ}
    (h:∀b,Rigid (p b) (q b) (z b)) :
    Rigid (g u p) (g u q) (fun i=>liftJet u (fun b=>z b i)) := by
  intro c hp hz
  have rep (i:Fin 6) : ∃f:β→ℝ,g u f=c i := by
    induction c i using Germ.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  choose t ht using rep
  let a := fun b (i:Fin 6)=>t i b
  rw [show c=(fun i=>g u (t i)) from (funext ht).symm] at hp hz ⊢
  have h₁ : ∀ᶠ b in (u:Filter β),form (a b) (p b) (q b)=0 := Germ.coe_eq.mp hp
  have h₂ : ∀ᶠ b in (u:Filter β),∀i,form (a b) (z b i).x (z b i).y=0 :=
    eventually_all.mpr (fun i=>Germ.coe_eq.mp (hz i))
  funext i
  apply Germ.coe_eq.mpr
  filter_upwards [h₁,h₂] with b k l
  exact congrFun (h b _ k l) i
abbrev Ends := I → (ℝ×ℝ)×(ℝ×ℝ)
structure Scene (d:ℕ) where
  f : Poly
  deg : f.totalDegree≤d
  w : Ends
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  m : I→ℝ
  n : I→ℝ
  z : I→Jet ℝ
  regular : ∀i,Regular f (z i)
  left : ∀i,Ray p q (w i).1.1 (w i).1.2 (m i) (z i)
  right : ∀i,Ray r s (w i).2.1 (w i).2.2 (n i) (z i)
  ne : p≠r
  rigid : Rigid p q z
def spec {d:ℕ} (w:Scene d) : {f:Poly // f.totalDegree≤d} × Ends := (⟨w.f,w.deg⟩,w.w)
theorem center_curve (d:ℕ) : Covered (@spec d) (fun w=>atXY w.p w.q) := by
  apply cover
  intro U axes
  obtain ⟨D,hD⟩:=axes false
  obtain ⟨E,hE⟩:=axes true
  let m:=fun i=>g U (fun w:Scene d=>w.m i)
  let n:=fun i=>g U (fun w:Scene d=>w.n i)
  let z:=fun i=>liftJet U (fun w:Scene d=>w.z i)
  have l (i:I) := ray_lift (u:=U) (fun w:Scene d=>w.left i)
  have r (i:I) := ray_lift (u:=U) (fun w:Scene d=>w.right i)
  apply no_two (p:=g U Scene.p) (q:=g U Scene.q) (r:=g U Scene.r) (s:=g U Scene.s)
    (m:=m) (n:=n) z (diff (fun w:Scene d=>w.ne)) (rigid_lift (fun w:Scene d=>w.rigid))
    (fun i=>(l i).base) (fun i=>(r i).base) _ D E
    (by simpa [values,atXY] using hD false)
    (by simpa [values,atXY] using hD true)
    (by simpa [values,atXY] using hE false)
    (by simpa [values,atXY] using hE true)
  intro δ i
  have ht : Travels δ (z i) :=
    travels δ (fun w:Scene d=>w.z i) (fun a=>a.1.val) (fun a=>a.1.property)
      (fun w=>w.regular i)
  exact ((l i).motion ht (fixed U spec δ (fun a=>(a.2 i).1.1))
    (fixed U spec δ (fun a=>(a.2 i).1.2))).trans
    ((r i).motion ht (fixed U spec δ (fun a=>(a.2 i).2.1))
      (fixed U spec δ (fun a=>(a.2 i).2.2))).symm
end
end CapRay101
end

/- CapFreeCount101 -/
section
namespace CapFreeCount101
open CapImplicit101 CapGridData101 CapWitness101 CapFlex101 CapRay101 CapArc101 CapConic101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {ι : Type} {D J n b K d k : ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ} {R S:Finset (ι×ι)} {U V:ℝ→Finset ℝ} {B:(ι×ι)→I→ι×ι}
structure Sight (D:ℕ) (E:Finset ι) (X Z P A:ι→ℝ) (Y:ℝ→ℝ) where
  f : Poly
  deg : f.totalDegree≤D
  j : ℝ→Jet ℝ
  posx : ∀t,(j t).x=t
  posy : ∀t,(j t).y=Y t
  reg : ∀e∈E,Regular f (j (Z e))
  ray : ∀e∈E,Ray (P e) (Y (P e)) (X e) (Y (X e)) (A e) (j (Z e))
variable (h: Input D J n E X Z P A Y) (o:Output 69 b K n E X Z P R U V B) (w:Sight D E X Z P A Y)
def Good (w:Sight D E X Z P A Y) (B:(ι×ι)→I→ι×ι) (r:ι×ι) :=
  Rigid (P r.1) (Y (P r.1)) (fun i=>w.j (Z (B r i).1))
def pack (Y:ℝ→ℝ) (k:I→ℝ×ℝ) : Ends :=
  fun i=>(((k i).1,Y (k i).1),((k i).2,Y (k i).2))
def scene (h:Input D J n E X Z P A Y) (o:Output 69 b K n E X Z P R U V B)
    (w:Sight D E X Z P A Y) (r:ι×ι) (hr:r∈R) (hh:Good w B r) : Scene D :=
  { f := w.f
    deg := w.deg
    w := pack Y (key X B r).2
    p := P r.1
    q := Y (P r.1)
    r := P r.2
    s := Y (P r.2)
    m := fun i=>A (B r i).1
    n := fun i=>A (B r i).2
    z := fun i=>w.j (Z (B r i).1)
    regular := fun i=>w.reg _ (o.valid r hr i).1
    left := fun i=>by
      have l:=w.ray _ (o.valid r hr i).1
      rw [(o.centers r hr i).1] at l
      exact l
    right := fun i=>by
      have u:=o.valid r hr i
      have l:=w.ray _ u.2.1
      rw [(o.centers r hr i).2,←u.2.2.2] at l
      exact l
    ne := fun he=>by
      have s:=o.path hr
      exact s.2.2.1 (h.zp s.1 s.2.1 (Prod.ext s.2.2.2 he))
    rigid := hh }
include h o in
theorem good_count (hs:S⊆R) (hg:∀r∈S,Good w B r)
    (roots:∀p:{f:Poly // f.totalDegree≤D} × Ends,∃f:Poly,f≠0 ∧ f.totalDegree≤d ∧
      ∀t:Scene D,spec t=p → ev f t.p t.q=0)
    (sp:Scarce Y (E.image P) d k) :
    S.card≤n*n*((b*b)^69)*k := by
  apply endpoint_budget h o (by decide) hs
  intro key₀
  obtain ⟨f,nz,deg,all⟩:=roots (⟨w.f,w.deg⟩,pack Y key₀.2)
  refine ⟨_,sp f nz deg,?_⟩
  intro r hr e
  have t:=o.path (hs hr)
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ t.1,?_⟩
  exact all (scene h o w r (hs hr) (hg r hr)) (by subst key₀;rfl)
include h o in
theorem other_count (hs:S⊆R) (hb:∀r∈S,¬Good w B r)
    (thin:Thin Y (E.image Z)) (sp:Scarce Y (E.image P) 2 k) :
    S.card≤n*n*(2^b*k) := by
  have h₀ : Small S (fun r=>(Z r.1,P r.2)) (n*n) :=
    Small.prod (s:=S) (f:=fun r=>Z r.1) (g:=fun r=>P r.2)
      ⟨E.image Z,h.nz,fun _ hr=>Finset.mem_image_of_mem _ (o.path (hs hr)).1⟩
      ⟨E.image P,h.np,fun _ hr=>Finset.mem_image_of_mem _ (o.path (hs hr)).2.1⟩
  have h₁ : Small S (fun r=>((Z r.1,P r.2),P r.1)) (n*n*(2^b*k)) := by
    apply h₀.push (fun r=>P r.1)
    rintro ⟨z,q⟩
    obtain ⟨T,ht,hT⟩:=nearby thin (o.sizeV z) sp
    refine ⟨T,ht,?_⟩
    intro r hr e
    have eq : Z r.1=z := (Prod.mk.inj e).1
    subst z
    let Pts := Finset.univ.image (fun i=>Z (B r i).1)
    have sz : Pts.card = 69 := by
      unfold Pts
      rw [Finset.card_image_of_injective _ (o.distinct _ (hs hr)),Finset.card_univ]
      exact Fintype.card_fin _
    have hv : Pts⊆V (Z r.1) := by
      intro p hp
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
      exact (o.near _ (hs hr) i).2.2
    have hz : Pts⊆E.image Z := by
      intro p hp
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ (o.valid _ (hs hr) i).1
    by_contra out
    apply hb r hr
    intro c hc hall
    by_contra nz
    apply out
    refine hT _ (Finset.mem_image_of_mem _ (o.path (hs hr)).1) Pts hv hz sz.ge c nz hc ?_
    intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
    simpa only [w.posx,w.posy] using hall i
  apply h₁.result
  intro r hr t ht eq
  have a:=o.path (hs hr)
  have c:=o.path (hs ht)
  obtain ⟨more,pp⟩:=Prod.mk.inj eq
  obtain ⟨zz,qq⟩:=Prod.mk.inj more
  exact Prod.ext (h.zp a.1 c.1 (Prod.ext zz pp))
    (h.zp a.2.1 c.2.1 (Prod.ext (a.2.2.2.symm.trans (zz.trans c.2.2.2)) qq))
theorem force (D J:ℕ) (hj:0<J) :
    ∃d K N:ℕ,0<K ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ},
      N≤n → Input D J n E X Z P A Y → Sight D E X Z P A Y → Thin Y (E.image Z) →
      ∃f:Poly,f≠0 ∧ f.totalDegree≤d ∧
        n≤K*((E.image P).filter (fun x=>ev f x (Y x)=0)).card := by
  obtain ⟨d,hd⟩:=center_curve D
  obtain ⟨b,K,N,_,_,hN,run⟩:=CapGrid101.grid D J 69 hj
  let c := (b*b)^69+2^b
  let L := K*c+1
  refine ⟨max d 2,L,N,Nat.zero_lt_succ _,?_⟩
  intro ι n E X Z P A Y hn h w thin
  by_contra bad
  have pos:=hN.trans_le hn
  obtain ⟨R,U,V,B,o⟩:=run hn h
  let k:=n/L
  have sc (i:ℕ) (hi:i≤ max d 2) : Scarce Y (E.image P) i k := by
    intro f nz hf
    exact (Nat.le_div_iff_mul_le (show 0<L from Nat.zero_lt_succ _)).mpr (by
      rw [Nat.mul_comm]
      exact (not_le.mp (fun e=>bad ⟨f,nz,hf.trans hi,e⟩)).le)
  have one:=good_count h o w (Finset.filter_subset (Good w B) R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) hd (sc d (le_max_left _ _))
  have two:=other_count h o w (Finset.filter_subset (fun r=>¬Good w B r) R)
    (fun _ hr=>(Finset.mem_filter.mp hr).2) thin (sc 2 (le_max_right _ _))
  have both:=Nat.add_le_add one two
  rw [Finset.card_filter_add_card_filter_not] at both
  have hb : R.card≤n^2*(c*k) := both.trans (by unfold c;exact le_of_eq (by ring))
  have le : n^2*n≤n^2*(K*c*k) := by
    calc
      _ = n^3 := by ring
      _ ≤ K*R.card := o.dense
      _ ≤ K*(n^2*(c*k)) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have r := Nat.le_of_mul_le_mul_left le (Nat.pow_pos pos)
  have kk : (K*c+1)*k ≤ n := Nat.mul_div_le n L
  rw [Nat.add_mul,Nat.one_mul] at kk
  have hk : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left
    (show K*c*k+k ≤ K*c*k+0 from (kk.trans r).trans (Nat.le_refl _)))
  rw [hk,Nat.mul_zero] at r
  omega
theorem web (d J:ℕ) (hj:0<J) :
    ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Input d J n E X Z P A Y → CapWebCount101.Panel d E X Z P → False :=
  CapWebCount101.web_count CapGrid101.grid d J hj
end
end CapFreeCount101
end

/- CapForceRole101 -/
section
namespace CapForceRole101
open CapImplicit101 CapGridData101 CapArc101 CapGridRecord101 CapSmooth101 CapCurveRegular101
open CapRay101 CapFreeCount101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A X P:ι→ℝ} {Y:ℝ→ℝ}
def count (E:Finset ι) (P:ι→ℝ) (x:ℝ) := (E.filter (fun e=>P e=x)).card
theorem trim (den:n^2≤J*E.card) (size:(E.image P).card≤n) :
    ∃F⊆E,n^2≤2*J*F.card ∧ ∀x∈F.image P,n≤2*J*count E P x := by
  let large:=fun e=>n≤2*J*count E P (P e)
  let F:=E.filter large
  let G:=E.filter (fun e=>¬large e)
  refine ⟨F,Finset.filter_subset _ _,?_,?_⟩
  · have tot:F.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    have sz:(G.image P).card≤n:=(Finset.card_le_card
      (Finset.image_mono P (show G⊆E from Finset.filter_subset _ _))).trans size
    have small:2*J*G.card≤n^2:=calc
      _ = ∑x∈G.image P,2*J*count G P x := by
        rw [←Finset.mul_sum]
        congr 1
        exact Finset.card_eq_sum_card_fiberwise (f:=P) (fun _ he=>Finset.mem_image_of_mem _ he)
      _ ≤ ∑_∈G.image P,n := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
        have hn:¬n≤2*J*count E P (P e):=(Finset.mem_filter.mp he).2
        apply le_trans _ (le_of_not_ge hn)
        exact Nat.mul_le_mul_left _ (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      _ = (G.image P).card*n:=by simp
      _ ≤ n^2:=by rw [sq];exact Nat.mul_le_mul_right _ sz
    rw [←tot] at den
    nlinarith only [den,small]
  intro x hx
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp he).2
theorem lift (W:Finset ℝ) (hW:n≤k*W.card) (h:∀x∈W,n≤J*count E P x) :
    n^2≤k*J*(E.filter (fun i=>P i∈W)).card := by
  let F:=E.filter (fun i=>P i∈W)
  have mass:W.card*n≤J*F.card:=calc
    _ = ∑_∈W,n:=by simp
    _ ≤ ∑x∈W,J*count F P x := by
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans (h x hx)
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro e he
      obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₁,by rw [h₂];exact hx⟩,h₂⟩
    _ = J*F.card:=by
      rw [←Finset.mul_sum]
      congr 1
      exact (Finset.card_eq_sum_card_fiberwise (s:=F) (f:=P) (t:=W)
        (fun _ he=>(Finset.mem_filter.mp he).2)).symm
  rw [sq,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right n hW).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ mass)
theorem force_role (D J:ℕ) (hj:0<J) : ∃d K N:ℕ,0<K ∧
    ∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → n^2≤J*E.card → Ready D E (role 1) A Y →
    ∀p:Fin 4,0≠p → 1≠p → ∃G⊆E,n^2≤K*G.card ∧ OnRole d G (role p) Y := by
  obtain ⟨d,k,N,hk,run⟩:=CapFreeCount101.force D (2*J) (by omega)
  refine ⟨d,k*(2*J),N,Nat.mul_pos hk (by omega),?_⟩
  intro ι n E role A Y large h den ready p xz zp
  obtain ⟨F,sub,den',thick⟩:=trim den (h.size p)
  have r:=restrict h sub
  have inp:=r.input den' p xz zp
  obtain ⟨f,_,deg,ok⟩:=ready.sub sub
  let sight:Sight D F (role 0) (role 1) (role p) A Y :=
    ⟨f,deg,jet Y f,fun _=>rfl,fun _=>rfl,fun e he=>(ok e he).1,
    fun e he=>⟨r.diff _ _ (Ne.symm xz) e he,r.diff 1 0 (by decide) e he,
      r.diff _ _ zp e he,(r.line p 0 e he).symm,(r.line 1 0 e he).symm,
      (ok e he).2.2⟩⟩
  obtain ⟨g,nz,deg',mass⟩:=run large inp sight (r.thin 1)
  let W:=(F.image (role p)).filter (fun x=>ev g x (Y x)=0)
  have risen:=CapForceRole101.lift (E:=E) (P:=role p) (J:=2*J) W mass
    (fun x hx=>thick x (Finset.mem_filter.mp hx).1)
  exact ⟨E.filter (fun e=>role p e∈W),Finset.filter_subset _ _,risen,
    g,nz,deg',fun _ he=>(Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2⟩
theorem all_ready (D J:ℕ) : ∃d K N:ℕ,0<K ∧
    ∀{ι:Type} {n:ℕ} {E:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ},
    N≤n → Record D n E role A Y → n^2≤J*E.card →
    ∃G⊆E,n^2≤K*G.card ∧ ∀i:Fin 4,Ready d G (role i) A Y := by
  obtain ⟨a,na,ha,ra⟩:=regularize D J
  obtain ⟨d₂,b,nb,hb,rb⟩:=force_role D a ha
  obtain ⟨d₃,c,nc,_,rc⟩:=force_role D b hb
  obtain ⟨u,nu,_,ru⟩:=regularize D c
  obtain ⟨v,nv,_,rv⟩:=regularize d₂ u
  obtain ⟨w,nw,hw,rw⟩:=regularize d₃ v
  refine ⟨D+d₂+d₃,w,na+nb+nc+nu+nv+nw,hw,?_⟩
  intro ι n E role A Y large h den
  obtain ⟨Ea,sa,da,one⟩:=ra (by omega : na≤n) h den 1 (h.curve 1 (by decide))
  have h₁:=restrict h sa
  obtain ⟨Eb,sb,db,two⟩:=rb (by omega : nb≤n) h₁ da one 2 (by decide) (by decide)
  have h₂:=restrict h₁ sb
  obtain ⟨Ec,sc,dc,three⟩:=rc (by omega : nc≤n) h₂ db (one.sub sb) 3 (by decide) (by decide)
  have h₃:=restrict h₂ sc
  obtain ⟨Eu,su,du,zero⟩:=ru (by omega : nu≤n) h₃ dc 0 (h₃.curve 0 (by decide))
  have h₄:=restrict h₃ su
  obtain ⟨Ev,sv,dv,left⟩:=rv (by omega : nv≤n) h₄ du 2 (two.sub (su.trans sc))
  have h₅:=restrict h₄ sv
  obtain ⟨Ew,sw,dw,right⟩:=rw (by omega : nw≤n) h₅ dv 3 (three.sub (sv.trans su))
  have s₀:=sw.trans sv
  have s₁:=((s₀.trans su).trans sc).trans sb
  refine ⟨Ew,s₁.trans sa,dw,?_⟩
  intro i
  have eq:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
  rcases eq with rfl|rfl|rfl|rfl
  · exact (zero.sub s₀).widen (by omega)
  · exact (one.sub s₁).widen (by omega)
  · exact (left.sub sw).widen (by omega)
  exact right.widen (by omega)
end
end CapForceRole101
end


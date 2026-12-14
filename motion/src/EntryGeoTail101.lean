import EntryGeoWeb101
/- CapRecordBound101 -/
section
namespace CapRecordBound101
open CapImplicit101 CapGridData101 CapGridRecord101 CapSmooth101 CapCurveRegular101
open CapWeb101 (Hit Triple s t S)
open CapShapes101 CapWebCount101 CapForceRole101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}
structure Sheet (d:ℕ) (E:Finset ι) (role:Fin 4→ι→ℝ) (A:ι→ℝ) (Y:ℝ→ℝ) where
  f : Fin 4→Poly
  nz : ∀i,f i≠0
  deg : ∀i,(f i).totalDegree≤d
  ok : ∀i,∀e∈E, Regular (f i) (jet Y (f i) (role i e)) ∧
    (jet Y (f i) (role i e)).v ≠ 0 ∧ (jet Y (f i) (role i e)).u ≠ A e
variable (h:Record D n E role A Y) (T:Sheet d E role A Y)
def Sheet.j (T:Sheet d E role A Y) (i:Fin 4) (e:ι) := jet Y (T.f i) (role i e)
def Sheet.bad (T:Sheet d E role A Y) (i j l:Fin 4) :=
  E.filter (fun e=>S (A e) (T.j i e) (T.j j e) (T.j l e)≠0)
include h T in
theorem input (i j l:Fin 4) (hij:i≠j) (hil:i≠l) (hjl:j≠l)
    (sub:F⊆E) (den:n^2≤J*F.card) :
    Input d J n F (role i) (role j) (role l) A Y := by
  have r:=restrict h sub
  exact ⟨den,r.size _,r.size _,r.size _,r.pair i j hij,r.pair i l hil,r.pair j l hjl,
    r.slope _,r.slope _,r.diff i l hil,r.diff j l hjl,r.line _ _,r.line _ _,
    ⟨T.f i,T.nz i,T.deg i,fun e he=>(T.ok i e (sub he)).1.1⟩,
    ⟨T.f j,T.nz j,T.deg j,fun e he=>(T.ok j e (sub he)).1.1⟩⟩
include h T in
theorem panel (i j l:Fin 4) (hij:i≠j) (hil:i≠l) (hjl:j≠l)
    (hn:E.Nonempty) : Nonempty (Panel d (T.bad i j l) (role i) (role j) (role l)) := by
  let c:Curves d:=⟨T.f i,T.f j,T.f l,T.deg i,T.deg j,T.deg l⟩
  let b:=fun e=>Y (role i e)-A e*role i e
  have hit (r:Fin 4) (e:ι) (he:e∈E):Hit (A e) (b e) (T.j r e):=by
    refine ⟨?_,(T.ok r e he).2.2⟩
    change Y (role r e)=A e*role r e+(Y (role i e)-A e*role i e)
    linear_combination -(h.line r i e he)
  let mk:=(fun e (he:e∈E)=>(⟨c,T.j i e,T.j j e,T.j l e,A e,b e,(T.ok i e he).1,
    (T.ok j e he).1,(T.ok l e he).1,⟨hit _ e he,hit _ e he,hit _ e he,
    h.diff j i hij.symm e he,h.diff l i hil.symm e he,h.diff j l hjl e he⟩⟩:Mark d))
  obtain ⟨e₀,h₀⟩:=hn
  let m:=fun e=>if he:e∈E then mk e he else mk e₀ h₀
  have eq (e:ι) (he:e∈E):m e=mk e he:=dif_pos he
  refine ⟨⟨c,m,?_,?_,?_,?_,?_⟩⟩
  all_goals
    intro e he
    obtain ⟨he',hz⟩:=Finset.mem_filter.mp he
    rw [eq e he']
  all_goals first | exact hz | rfl
theorem four (a b c d:ℝ) (ha:a≠0) :
    (a+b+c≠0 ∨ a+b+d≠0) ∨ (a+c+d≠0 ∨ b+c+d≠0) := by
  by_contra! h
  apply ha
  linarith only [h.1.1,h.1.2,h.2.1,h.2.2]
include T in
theorem covered :
    E ⊆ (T.bad 0 1 2 ∪ T.bad 0 1 3) ∪ (T.bad 0 2 3 ∪ T.bad 1 2 3) := by
  intro e he
  have ok:=T.ok 0 e he
  have ne:s (A e) (T.j 0 e)≠0 := mul_ne_zero (neg_ne_zero.mpr ok.2.1)
    (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr ok.2.2)))
  rcases four _ (s (A e) (T.j 1 e)) (s (A e) (T.j 2 e)) (s (A e) (T.j 3 e)) ne
    with (z|z)|(z|z)
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,z⟩))))
  · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,z⟩))))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,z⟩))))
  exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,z⟩))))
include T in
theorem clash (den:n^2≤k*E.card) (small:∀i j l:Fin 4,i≠j→i≠l→j≠l→
    4*k*(T.bad i j l).card<n^2) : False := by
  have a:=small 0 1 2 (by decide) (by decide) (by decide)
  have b:=small 0 1 3 (by decide) (by decide) (by decide)
  have c:=small 0 2 3 (by decide) (by decide) (by decide)
  have z:=small 1 2 3 (by decide) (by decide) (by decide)
  have card:=((Finset.card_le_card (covered T)).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
  have rough:=Nat.mul_le_mul_left k card
  nlinarith only [a,b,c,z,rough,den]
theorem bound (D J:ℕ) : Bound D J := by
  obtain ⟨d,k,N,hk,run⟩:=all_ready D J
  obtain ⟨L,stop⟩:=CapFreeCount101.web d (4*k) (by omega)
  refine ⟨N+L+1,?_⟩
  intro ι n E role A Y large h
  by_contra! den
  obtain ⟨F,sub,den',ok⟩:=run (by omega : N≤n) h den
  have hn:F.Nonempty:=by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty,Nat.mul_zero] at den'
    exact (not_lt_of_ge den') (Nat.pow_pos (by omega))
  have hf:=restrict h sub
  choose f nz deg reg using (show ∀i,∃g:Poly,g≠0 ∧ g.totalDegree≤d ∧
    ∀e∈F,Regular g (jet Y g (role i e)) ∧ (jet Y g (role i e)).v ≠ 0 ∧
    (jet Y g (role i e)).u ≠ A e from ok)
  let B:Sheet d F role A Y:=⟨f,nz,deg,reg⟩
  apply clash B den'
  intro i j l hij hil hjl
  by_contra! dense
  have hh:B.bad i j l⊆F:=Finset.filter_subset _ _
  obtain ⟨w⟩:=panel hf B i j l hij hil hjl hn
  exact stop (by omega : L≤n) (input hf B i j l hij hil hjl hh dense) w
end
end CapRecordBound101
end

/- CapGridGeom101 -/
section
namespace CapGridGeom101
open Filter Classical
noncomputable section
open Finset CapVal101 CapGridLift101 CapAD101
set_option maxHeartbeats 1000000
variable {ι:Type} {V:List ι} {E:List (Quad ι)} {W:ι→Vec} {l:Lens} {a b c:ι} {e:Quad ι}
def det (x y z t u v:ℝ) := (x-u)*(t-v)-(y-v)*(z-u)
theorem original (l:Lens) (x y z t u v:ℝ) :
    orient3 (l.pre x y) (l.pre z t) (l.pre u v)=det x y z t u v := by
  simp [det,orient3,wedge,Lens.pre]
  ring
theorem scaling {r s t:ℝ} {a b c x y z:Vec}
    (ha:∀i,r*x i=a i) (hb:∀i,s*y i=b i) (hc:∀i,t*z i=c i) :
    orient3 a b c=r*s*t*orient3 x y z := by
  simp only [orient3,wedge,←ha,←hb,←hc]
  ring
theorem normalized {a b c:Vec} (ha:l.h a≠0) (hb:l.h b≠0) (hc:l.h c≠0) :
    orient3 a b c=0 ↔ det (l.x a) (l.y a) (l.x b) (l.y b) (l.x c) (l.y c)=0 := by
  rw [scaling (l.lens_eq ha) (l.lens_eq hb) (l.lens_eq hc),original]
  exact mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero ha hb) hc)
theorem avoid (S:Finset ι) (f g:ι→ℝ) :
    ∃u:ℝ,∀i∈S,f i+u*g i=0 → f i=0 ∧ g i=0 := by
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset (S.image (fun i => -f i/g i))
  refine ⟨u,?_⟩
  intro i hi e
  by_cases hg:g i=0
  · exact ⟨by simpa [hg] using e,hg⟩
  have he : -f i/g i=u := (div_eq_iff hg).mpr (by linarith)
  exact (hu (mem_image.mpr ⟨i,hi,he⟩)).elim
theorem pole (h:DistinctPoints V W) :
    ∃u v:ℝ,∀i∈V,W i 2+u*W i 0+v*W i 1≠0 := by
  obtain ⟨u,hu⟩ := avoid V.toFinset (fun i => W i 2) (fun i => W i 0)
  obtain ⟨v,hv⟩ := avoid V.toFinset (fun i => W i 2+u*W i 0) (fun i => W i 1)
  refine ⟨u,v,?_⟩
  intro i hi e
  have m := List.mem_toFinset.mpr hi
  obtain ⟨e',h₁⟩ := hv i m e
  obtain ⟨h₂,h₀⟩ := hu i m e'
  obtain ⟨j,hj⟩ := h.nz i hi
  fin_cases j <;> exact hj (by assumption)
theorem project (h:DistinctPoints V W) :
    ∃l:Lens, (∀i∈V,l.h (W i)≠0) ∧ Set.InjOn (fun i => l.x (W i)) (V.toFinset:Set ι) := by
  obtain ⟨u,v,hv⟩ := pole h
  let k : Lens := ⟨u,v,0⟩
  have hn (i) (hi:i∈V) : k.h (W i)≠0 := hv i hi
  let f (p:ι×ι) := k.x (W p.1)-k.x (W p.2)
  let g (p:ι×ι) := k.y (W p.1)-k.y (W p.2)
  obtain ⟨t,ht⟩ := avoid (V.toFinset ×ˢ V.toFinset) f g
  let l : Lens := ⟨u,v,t⟩
  have eq (i:ι) : l.x (W i)=k.x (W i)+t*k.y (W i) := by
    simp [l,k,Lens.x,Lens.h,Lens.y,add_div,mul_div_assoc]
  refine ⟨l,hv,?_⟩
  intro a ha b hb he
  change l.x (W a)=l.x (W b) at he
  rw [eq,eq] at he
  have h₁ : f (a,b)+t*g (a,b)=0 := by dsimp only [f,g];linarith
  obtain ⟨ex,ey⟩ := ht (a,b) (mem_product.mpr ⟨ha,hb⟩) h₁
  have xe : k.x (W a)=k.x (W b) := sub_eq_zero.mp ex
  have ye : k.y (W a)=k.y (W b) := sub_eq_zero.mp ey
  have ma := List.mem_toFinset.mp ha
  have mb := List.mem_toFinset.mp hb
  by_contra ne
  obtain ⟨i,j,neq⟩ := h.distinct a ma b mb ne
  apply neq
  unfold wedge
  rw [←k.lens_eq (hn a ma) i,←k.lens_eq (hn a ma) j,
    ←k.lens_eq (hn b mb) i,←k.lens_eq (hn b mb) j,xe,ye]
  ring
structure View (V:List ι) (W:ι→Vec) where
  l : Lens
  nz : ∀i∈V,l.h (W i)≠0
  sep : ∀a∈V,∀b∈V,l.x (W a)=l.x (W b) → a=b
  Y : ℝ→ℝ
  eqn : ∀a∈V,Y (l.x (W a))=l.y (W a)
theorem view (h:DistinctPoints V W) : Nonempty (View V W) := by
  obtain ⟨l,nz,ne⟩ := project h
  have sep (a) (ha:a∈V) (b) (hb:b∈V) : l.x (W a)=l.x (W b) → a=b :=
    ne (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  have aux (x:ℝ) : ∃y:ℝ,∀a∈V,l.x (W a)=x → y=l.y (W a) := by
    by_cases hit:∃a∈V,l.x (W a)=x
    · obtain ⟨a,ha,rfl⟩ := hit
      exact ⟨l.y (W a),fun b hb e => by rw [sep b hb a ha e]⟩
    exact ⟨0,fun b hb e => (hit ⟨b,hb,e⟩).elim⟩
  choose Y eq using aux
  exact ⟨⟨l,nz,sep,Y,fun a ha => eq _ a ha rfl⟩⟩
namespace View
variable (h:View V W)
def x (h:View V W) (i:ι) := h.l.x (W i)
theorem orient (ha:a∈V) (hb:b∈V) (hc:c∈V) :
    orient3 (W a) (W b) (W c)=0 ↔
      det (h.x a) (h.Y (h.x a)) (h.x b) (h.Y (h.x b)) (h.x c) (h.Y (h.x c))=0 := by
  unfold x
  rw [h.eqn _ ha,h.eqn _ hb,h.eqn _ hc]
  exact normalized (h.nz _ ha) (h.nz _ hb) (h.nz _ hc)
theorem on_line {m t:ℝ} (ha:a∈V) (hb:b∈V) (hc:c∈V)
    (ea:h.Y (h.x a)=m*h.x a+t) (eb:h.Y (h.x b)=m*h.x b+t)
    (ec:h.Y (h.x c)=m*h.x c+t) : orient3 (W a) (W b) (W c)=0 := by
  rw [h.orient ha hb hc,ea,eb,ec]
  unfold det
  ring
theorem thin (hl:ThinLines V W) :
    CapArc101.Thin h.Y (V.toFinset.image h.x) := by
  intro m t
  let P (a:ι) := h.Y (h.x a) = m*h.x a+t
  let S := V.toFinset.filter P
  have sub : CapArc101.line h.Y (V.toFinset.image h.x) m t ⊆ S.image h.x := by
    intro z hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,eq⟩)
  apply ((card_le_card sub).trans card_image_le).trans
  by_cases small:S.card≤1
  · omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  have ma := List.mem_toFinset.mp (mem_filter.mp ha).1
  have mb := List.mem_toFinset.mp (mem_filter.mp hb).1
  apply le_trans _ (hl a ma b mb ne)
  rw [pop_filter]
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro i hi
  obtain ⟨mi,eq⟩ := mem_filter.mp hi
  have mm := List.mem_toFinset.mp mi
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mm,decide_eq_true
    (h.on_line mm ma mb eq (mem_filter.mp ha).2 (mem_filter.mp hb).2)⟩)
end View
end
end CapGridGeom101
end

/- CapGridChart101 -/
section
namespace CapGridChart101
open Filter Classical
noncomputable section
open Finset CapVal101 CapGridLift101 CapGridGeom101 CapAD101 CapGridRecord101
set_option maxHeartbeats 1000000
variable {ι:Type} {V:List ι} {E:List (Quad ι)} {W:ι→Vec} {a b c:ι} {e f:Quad ι} {z:ι→Prop} {T:Finset (Quad ι)} {r:Quad ι→Fin 4→ι}
theorem reorder (hp:proper e) (hd:doubleZero z e) :
    ∃w:Fin 4→ι, (∀i,attends e (w i)) ∧ Function.Injective w ∧
      ∀i:Fin 4,i.val<2 → z (w i) := by
  obtain ⟨⟨a,b⟩,hs,h₁,h₂⟩ := hd
  have h : inner e a b := Or.inl hs
  obtain ⟨ha,hb⟩ := inner_attends h
  have ne : a≠b := by simp [edges] at hs; simp [proper] at hp;grind
  let S := [e.a,e.b,e.c,e.d].toFinset
  have mem (i:ι) : i ∈ S ↔ attends e i := by simp [S,attends]
  have sz : S.card = 4 := List.toFinset_card_of_nodup hp
  have big : 1 < ((S.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,(mem b).mpr hb⟩),
      card_erase_of_mem ((mem a).mpr ha),sz]; decide
  obtain ⟨c,hc,d,hd,ncd⟩ := one_lt_card.mp big
  obtain ⟨cb,ca,mc⟩ := mem_erase.mp hc |>.imp_right mem_erase.mp
  obtain ⟨db,da,md⟩ := mem_erase.mp hd |>.imp_right mem_erase.mp
  refine ⟨![a,b,c,d],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact (mem _).mp mc
    · exact (mem _).mp md
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i hi
    fin_cases i
    · exact h₁
    · exact h₂
    · contradiction
    · contradiction
variable (H:FrameGraph V E W) (h:View V W)
def slope (h:View V W) (e:Quad ι) := CapArc101.chord h.Y (h.x e.a) (h.x e.b)
def offset (h:View V W) (e:Quad ι) := h.Y (h.x e.b)-slope h e*h.x e.b
include H
theorem affine (he:e∈E) (ha:attends e a) :
    h.Y (h.x a)=slope h e*h.x a+offset h e := by
  obtain ⟨s,t,eq⟩ := H.col _ he _ ha
  have ha' := incident_mem H he ha
  have hx := (H.g.vertices _ he).1
  have hy := (H.g.vertices _ he).2.1
  have ne : h.x e.a≠h.x e.b := by
    intro heq
    have := h.sep _ hx _ hy heq
    have hp := H.g.properE _ he
    simp [proper,this] at hp
  have ho := (h.orient ha' hx hy).mp (span_orient_zero eq)
  unfold CapGridGeom101.det at ho
  unfold offset slope CapArc101.chord
  field_simp [sub_ne_zero.mpr ne]
  linarith
theorem unique (he:e∈E) (hf:f∈E) (ha:attends e a) (hb:attends f b)
    (hs:slope h e = slope h f) (hx:h.x a=h.x b) : e=f := by
  have ha' := affine H h he ha
  rw [hs,hx] at ha'
  have ho : offset h e=offset h f := by linarith [affine H h hf hb]
  by_contra ne
  obtain ⟨t,ht,off⟩ := H.apart _ he _ hf ne
  apply off
  have eq := affine H h he ht
  rw [hs,ho] at eq
  exact h.on_line (incident_mem H he ht) (H.g.vertices _ hf).1 (H.g.vertices _ hf).2.1
    eq (affine H h hf (Or.inl rfl)) (affine H h hf (Or.inr (Or.inl rfl)))
omit H in
theorem edge_list (T:Finset (Quad ι)) (ht:∀e∈T,proper e ∧ doubleZero z e) :
    ∃r:Quad ι→Fin 4→ι, ∀e∈T,(∀i,attends e (r e i)) ∧ Function.Injective (r e) ∧
        ∀i:Fin 4,i.val<2 → z (r e i) := by
  have aux (e:Quad ι) : ∃w:Fin 4→ι, e∉T ∨ (∀i,attends e (w i)) ∧ Function.Injective w ∧
      ∀i:Fin 4,i.val<2 → z (w i) := by
    by_cases he:e∈T
    · obtain ⟨w,hw⟩ := reorder (ht e he).1 (ht e he).2
      exact ⟨w, Or.inr hw⟩
    exact ⟨fun _ => e.a,Or.inl he⟩
  obtain ⟨w,hw⟩ := Classical.skolem.mp aux; exact ⟨w, fun e he => (hw e).resolve_left (fun hn => hn he)⟩
theorem chart (thin:ThinLines V W) {d D:ℕ} (hd:d≤D) {c:ℕ→ℝ}
    (hc:∃j∈(plane d).cols,c j≠0) (sub:∀e∈T,e∈E)
    (hits:∀e∈T,doubleZero (fun a => poly101 d c (W a)=0) e) :
    ∃role:Fin 4→Quad ι→ℝ, Record D V.length T role (slope h) h.Y := by
  obtain ⟨w,hw⟩ := edge_list T fun e he => ⟨H.g.properE _ (sub e he),hits e he⟩
  let u (i:Fin 4) (e:Quad ι) := h.x (w e i)
  have mem (i) (e) (he:e∈T) := incident_mem H (sub e he) ((hw e he).1 i)
  have sm (i) : T.image (u i) ⊆ V.toFinset.image h.x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (mem i e he))
  have ne (i j) (hij:i≠j) (e) (he:e∈T) : u i e≠u j e := fun eq =>
    hij ((hw e he).2.1 (h.sep _ (mem i e he) _ (mem j e he) eq))
  have eq (i) (e) (he:e∈T) : h.Y (u i e) = slope h e*u i e+offset h e :=
    affine H h (sub e he) ((hw e he).1 i)
  have line (i) (j) (e) (he:e∈T) :
      slope h e*(u i e-u j e)=h.Y (u i e)-h.Y (u j e) := by
    rw [eq i e he,eq j e he]
    ring
  refine ⟨u,fun i => ((card_le_card (sm i)).trans card_image_le).trans
    (List.toFinset_card_le _),?_,?_,ne,line,fun i => (h.thin thin).sub (sm i),?_⟩
  · intro i j hij e he f hf hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    have ef := line i j e he
    have ff := line i j f hf
    rw [h₁,h₂] at ef
    exact unique H h (sub e he) (sub f hf) ((hw e he).1 i) ((hw f hf).1 i)
      (mul_right_cancel₀ (sub_ne_zero.mpr (ne i j hij f hf)) (ef.trans ff.symm)) h₁
  · intro i e he f hf hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    exact unique H h (sub e he) (sub f hf) ((hw e he).1 i) ((hw f hf).1 i) h₁ h₂
  · intro i hi
    refine ⟨h.l.translated d c,h.l.nonzero hc,(h.l.degree d c).trans hd,?_⟩
    intro e he
    unfold u View.x
    rw [h.eqn _ (mem i e he)]
    exact h.l.vanishes (h.nz _ (mem i e he)) ((hw e he).2.2 i hi)
omit H in
theorem tail {D:ℕ} (hD:2≤D) (bound:Bound D (D^5)) :
    ∃N,CurveTail ℝ ι D N := by
  obtain ⟨N,ok⟩ := bound
  refine ⟨N,?_⟩
  intro V E W H thin big d _ hd c hc
  obtain ⟨h⟩ := view H.g.points
  let P := doubleZero (fun a => poly101 d c (W a)=0)
  let l := E.filter (fun e => decide (P e))
  have nd : l.Nodup := H.nd.filter _
  have valid (e) (he:e∈l.toFinset) : e∈E ∧ P e := by
    simpa only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] using he
  obtain ⟨u,hu⟩ := chart (T:=l.toFinset) H h thin hd hc
    (fun e he => (valid e he).1) (fun e he => (valid e he).2)
  have cnt := ok big hu
  rw [List.toFinset_card_of_nodup nd,mul_comm] at cnt
  rw [pop_filter]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr cnt.le
end
end CapGridChart101
end

/- CapCurveTail101 -/
section
namespace CapCurveTail101
noncomputable section
set_option autoImplicit false
theorem tail {ι:Type} (D:ℕ) (hD:2≤D) :
    ∃N, CapVal101.CurveTail ℝ ι D N :=
  CapGridChart101.tail hD (CapRecordBound101.bound D (D^5))
end
end CapCurveTail101
end

/- CapNoAdd101 -/
section
noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt} {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ} {e f : Quad V} {i j : V}
def coeff (a : Fin 10 → ℝ) (i : ℕ) : ℝ := if h : i < 10 then a ⟨i,h⟩ else 0
theorem cols : (plane 3).cols = [0,1,2,3,4,5,6,7,8,9] := rfl
theorem cubic (a : Fin 10 → ℝ) (x : Pt) : poly101 3 (coeff a) x = cube a x := by
  simp only [poly101,fs,cols,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [show (plane 3).mon 0 = [0,0,0] from rfl, show coeff a 0 = a 0 from rfl]
  rw [show (plane 3).mon 1 = [0,0,1] from rfl, show coeff a 1 = a 1 from rfl]
  rw [show (plane 3).mon 2 = [0,0,2] from rfl, show coeff a 2 = a 2 from rfl]
  rw [show (plane 3).mon 3 = [0,1,1] from rfl, show coeff a 3 = a 3 from rfl]
  rw [show (plane 3).mon 4 = [0,1,2] from rfl, show coeff a 4 = a 4 from rfl]
  rw [show (plane 3).mon 5 = [0,2,2] from rfl, show coeff a 5 = a 5 from rfl]
  rw [show (plane 3).mon 6 = [1,1,1] from rfl, show coeff a 6 = a 6 from rfl]
  rw [show (plane 3).mon 7 = [1,1,2] from rfl, show coeff a 7 = a 7 from rfl]
  rw [show (plane 3).mon 8 = [1,2,2] from rfl, show coeff a 8 = a 8 from rfl]
  rw [show (plane 3).mon 9 = [2,2,2] from rfl, show coeff a 9 = a 9 from rfl]
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cube]
  ring
theorem curve {p : Form} (hp : p ∈ C) (np : p ≠ 0) :
    ∃ c : ℕ → ℝ, (∃ j ∈ (plane 3).cols, c j ≠ 0) ∧ ∀ x, poly101 3 c x = p x := by
  obtain ⟨a,rfl⟩ := hp
  refine ⟨coeff a,?_,cubic a⟩
  by_contra! bad
  have h : a = 0 := by
    ext i
    have hi : i.val ∈ (plane 3).cols := by
      apply List.mem_range.mpr
      exact i.isLt
    simpa [coeff,i.isLt] using bad _ hi
  exact np (by rw [h,map_zero])
theorem noDense (V : Type) : NoDenseAdd V := by
  intro J
  obtain ⟨B,M,_,hh⟩ := many (V:=V) J
  let D := B^2+3
  obtain ⟨N,tail⟩ := CapCurveTail101.tail (ι:=V) D (by unfold D; omega)
  refine ⟨M+N+1,?_⟩
  intro S E Y q role label hs h thin ord roles add
  by_contra! bad
  obtain ⟨p,hp,np,size⟩ := hh (Y:=Y) (q:=q) ⟨h,thin,ord,roles⟩ add (by omega) bad
  obtain ⟨c,hc,hc'⟩ := curve hp np
  have cap := tail S E Y h thin (by omega) 3 (by decide) (by unfold D; omega) c hc
  simp only [hc'] at cap
  let m := pop E (doubleZero (fun i => p (Y i) = 0))
  have hm : 0 < m := by
    by_contra! he
    change S.length^2 ≤ B^2 * m at size
    have hp' : 0 < S.length^2 := pow_pos (by omega) _
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at size
    exact hp'.not_ge size
  have hD : B^2 < D^5 := lt_of_lt_of_le (show B^2 < D by unfold D; omega)
    (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) D)
  have strict := Nat.mul_lt_mul_of_pos_right hD hm
  exact strict.not_ge ((Nat.mul_le_mul_left (D^5) cap).trans
    ((Nat.mul_div_le _ _).trans size))
end CapNoAdd101
end
end


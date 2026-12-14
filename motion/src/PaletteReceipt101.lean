import PaletteBridge101
import ApertureBeamSample101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

def vertices (e:Quad V) := [e.a,e.b,e.c,e.d]

theorem vertex_eq : i∈vertices e ↔ attends e i := by simp [vertices,attends]

theorem slot_cost (q:Raw s t x y Z (A:K)) (a:0<A) (i:V) :
    (t.filter (fun e=>decide (i∈vertices e))).length≤s.length := by
  have ar : Arena s t x y Z A 1 := ⟨q.gr,q.sh,q.gp,q.bx,a,by decide⟩
  have h := visit ar (List.Sublist.refl t) i
  have u : (support s t).Sublist s := List.filter_sublist
  refine Nat.le_trans (List.Nodup.length_le_of_subset (q.gr.nd.filter _) ?_) (Nat.le_trans h u.length_le)
  intro e m
  obtain ⟨p,z⟩ := List.mem_filter.mp m
  exact mem.mpr ⟨p,vertex_eq.mp (of_decide_eq_true z)⟩

structure Bundle (s S:List V) (t P:List (Quad V))
    (x y:V→K) (Z:Quad V→K×K) (A H D d r:Nat) (F:List (Piece V)) : Prop where
  size : 0<A
  scale : 0<D
  mother : Raw S P x y Z (A:K)
  thin : ThinLines s (point x y)
  clean : (F.flatMap Prod.snd).Nodup
  active : ∀a∈F,a.1⊆S ∧ a.2.Sublist P
  covering : S.length*S.length≤D*(F.flatMap Prod.snd).length
  marks : ∀e∈P,AtMark s t x y Z (A:K) H e
  whole : ∀e∈P,∀f∈P,Near (D*S.length) (post s t x y Z e) (post s t x y Z f)
  inside : ∀a∈F,∀e∈a.2,∀f∈a.2,Near r (post s t x y Z e) (post s t x y Z f)
  broad : ∀a∈F,r≤D*a.1.length ∧ a.1.length≤D*r ∧
      a.1.length*a.1.length≤D*a.2.length
  templates : ∀a∈F,Raw a.1 a.2 x y Z (A:K) ∧ Strong a.1 a.2 d ∧
      Full a.2 x y Z ∧ Echoes S P a.1 a.2 x

def edition (b:Bundle s S t P x y Z A H D d r F) :
    Book V (Quad V) {a//a∈F} where
  labels := vertices
  sh a := a.val.1
  rows a := a.val.2
  D := D
  z := zeta (quota A H D)
  clean a := (b.templates a.val a.property).1.gr.nd
  cover a _ m := fun _ v=>incident_mem (b.templates a.val a.property).1.gr m (vertex_eq.mp v)
  density a := (b.broad a.val a.property).2.2
  degree a i _ := slot_cost (b.templates a.val a.property).1 b.size i

theorem edition_coverage (b:Bundle s S t P x y Z A H D d r F) :
    F.attach.flatMap (edition b).rows = F.flatMap Prod.snd := by
  rw [List.flatMap_subtype (g:=Prod.snd) (fun _ _=>rfl), List.unattach_attach]

theorem Bundle.compile (b:Bundle s S t P x y Z A H D d r F) :
    Boards s t x y Z (edition b) F.attach S A H D r := by
  have sub : F.attach.flatMap (edition b).rows ⊆ P := by
    rw [edition_coverage]
    intro e h
    obtain ⟨a,z,l⟩ := List.mem_flatMap.mp h
    exact (b.active a z).2.subset l
  refine ⟨b.size,b.scale,?_,?_,(fun a _=>(b.active _ a.property).1),
    ?_,Nat.le_refl _,?_,b.thin,(fun _ m=>b.marks _ (sub m)),
    (fun _ m _ n=>b.whole _ (sub m) _ (sub n)),fun a _=>b.inside _ a.property⟩
  · rw [edition_coverage]; exact b.clean
  · intro a _
    exact ⟨(b.broad _ a.property).1,(b.broad _ a.property).2.1⟩
  · intro e _
    exact ⟨vertex_eq.mpr (.inl rfl),vertex_eq.mpr (.inr (.inl rfl))⟩
  rw [edition_coverage]
  exact b.covering

def Receipt (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<d ∧ ∀N₀:Nat,∃r:Nat,N₀≤r ∧ ∀N:Nat,
    ∃i:Nat,N≤i ∧ ∃s S:List V,∃t P:List (Quad V),∃x y:V→K,∃Z:Quad V→K×K,
    ∃F:List (Piece V),π i s t x ∧ S⊆s ∧ P⊆t ∧ N≤S.length ∧
      Bundle s S t P x y Z A H D d r F

theorem Receipt.satisfies {π:Motion.Beacon.Sample V K} (h:Receipt π) : Batch π := by
  obtain ⟨A,H,D,d,p,a⟩ := h
  refine ⟨(A:K),d,A,H,D,(by have := cast_le (K:=K) (Nat.zero_le A);grind),p,?_⟩
  intro N₀
  obtain ⟨r,b,q⟩ := a N₀
  refine ⟨r,b,?_⟩
  intro N
  obtain ⟨i,ni,s,S,t,P,x,y,Z,F,u,v,j,m,ticket⟩ := q N
  exact ⟨_,edition ticket,S,s,P,t,x,y,x,y,Z,Z,F.attach,ticket.compile,List.mem_attach _,rfl,m,
    ticket.mother,(fun b=>(ticket.templates _ b.property).1),
    (fun b=>(ticket.templates _ b.property).2.1),
    (fun b=>(ticket.templates _ b.property).2.2.1),
    (fun b=>(ticket.active _ b.property).2.subset),
    (fun b=>(ticket.templates _ b.property).2.2.2),i,ni,s,t,u,v,j⟩

theorem occupancy {α β:Type} (list:List α) (f:α→List β) (p:α→Prop) :
    ((part list p).flatMap f).Sublist (list.flatMap f) := by
  induction list with
  | nil=>exact List.Sublist.refl []
  | cons a list ih=>
    by_cases h:p a
    · simp only [part,List.filter_cons,h,decide_true,ite_true,List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl _) ih
    simp only [part,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)

def gathered (grid:List Point) (piles:Point→List (Piece V)) (event:Piece V→Prop) :=
  grid.flatMap fun p=>part (piles p) event

theorem gathered_mem {grid:List Point} {event:Piece V→Prop} {a:Piece V} :
    a∈gathered grid piles event ↔ ∃p∈grid,a∈piles p ∧ event a := by
  refine ⟨fun m=>?_,?_⟩
  · obtain ⟨p,h,v⟩ := List.mem_flatMap.mp m
    exact ⟨p,h,mem.mp v⟩
  rintro ⟨p,h,v⟩
  exact List.mem_flatMap.mpr ⟨p,h,mem.mpr v⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.compiled (g:Districts s P c x y Z A H d k' r piles)
    (event:Piece V→Prop) (grid:List Point) (z:grid.Nodup) :
    ((gathered grid piles event).flatMap Prod.snd).Nodup := by
  induction grid with
  | nil=>simp [gathered]
  | cons p m ih=>
    obtain ⟨out,clean⟩:=List.nodup_cons.mp z
    change ((part (piles p) event ++ gathered m piles event).flatMap Prod.snd).Nodup
    rw [List.flatMap_append,List.nodup_append]
    refine ⟨(occupancy _ _ _).nodup (g.cut p).marks,ih clean,?_⟩
    rintro a u b v rfl
    obtain ⟨w,j,w'⟩:=List.mem_flatMap.mp u
    obtain ⟨s,i,s'⟩:=List.mem_flatMap.mp v
    obtain ⟨y,o,l,_⟩:=gathered_mem.mp i
    have x := (mem.mp (((g.cut p).guests _ (mem.mp j).1).2.subset w')).2
    have t := (mem.mp (((g.cut y).guests _ l).2.subset s')).2
    exact out ((x.symm.trans t).symm ▸ o)

theorem gathered_covers (grid:List Point) (all:∀e∈P,c e∈grid)
    (event:Piece V→Prop) :
    stock P c piles event ⊆ (gathered grid piles event).flatMap Prod.snd := by
  intro e h
  obtain ⟨m,a,l,n,g⟩ := mem.mp h
  exact List.mem_flatMap.mpr ⟨a,gathered_mem.mpr ⟨_,all e m,l,g⟩,n⟩

def qualifying (S:List V) (P:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (r D:Nat) (a:Piece V) :=
  r*r≤D*a.2.length ∧ Full a.2 x y Z ∧ Echoes S P a.1 a.2 x

def increase (A H D:Nat) := D + budget A H + budget A H * budget A H * D

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- From one selected strong sheet of the parent. No rank assumption
on the other children, no hypothesis of label-disjointness between
different cells, no assumed field or valuation data. -/
theorem district_bundle (ambient:Raw s t x y Z (A:K)) (pa:0<A) (q:Raw S P x y Z (A:K))
    (ok:∀e∈P,AtMark s t x y Z (A:K) H e) (pd:0<D)
    (near:∀e∈P,∀f∈P,Near (D*S.length) (post s t x y Z e) (post s t x y Z f))
    (nz:P≠[]) (pr:0<r)
    (g:Districts s P (zone s t x y Z r) x y Z A H d k' r piles)
    (hit:S.length*S.length ≤ D*(stock P (zone s t x y Z r) piles
      (qualifying S P x y Z r D)).length) :
    ∃F:List (Piece V),Bundle s S t P x y Z A H (increase A H D) d r F := by
  let event := qualifying S P x y Z r D
  let c := zone s t x y Z r
  let C := budget A H
  let D' := increase A H D
  obtain ⟨grid,clean,_,all⟩ := axis_grid _ nz pr near
  let F := gathered grid piles event
  have lift : (stock P c piles event).length ≤ (F.flatMap Prod.snd).length :=
    (cell q.gr.nd).length_le_of_subset (gathered_covers grid all event)
  have b : D≤D' := by unfold D' increase;omega
  have active (a:Piece V) (m:a∈F) :
      a.1⊆S ∧ a.2.Sublist P ∧ (∀e∈a.2,∀f∈a.2,
        Near r (post s t x y Z e) (post s t x y Z f)) ∧
        (r≤D'*a.1.length ∧ a.1.length≤D'*r ∧ a.1.length*a.1.length≤D'*a.2.length) ∧
        Raw a.1 a.2 x y Z (A:K) ∧ Strong a.1 a.2 d ∧ Full a.2 x y Z ∧ Echoes S P a.1 a.2 x := by
    obtain ⟨p,_,u,good⟩ := gathered_mem.mp m
    obtain ⟨z,v⟩ := (g.cut p).guests _ u
    obtain ⟨raw,str⟩ := (g.cut p).clean _ u
    have pt : a.2.Sublist P := v.trans List.filter_sublist
    have size : a.1.length ≤ C*r := Nat.le_trans z.length_le (g.bound p)
    have l : ∀e∈a.2,∀f∈a.2,Near r (post s t x y Z e) (post s t x y Z f) := by
      intro e he f hf
      exact slot_diameter r pr ((mem.mp (v.subset he)).2.trans (mem.mp (v.subset hf)).2.symm)
    refine ⟨?_,pt,l,⟨?_,?_,?_⟩,raw,str,good.2⟩
    · intro i m
      obtain ⟨f,k,h⟩ := (g.cut p).active _ u |>.2 _ m
      exact incident_mem q.gr (pt.subset k) h
    · have top := (Array101.Hol.Physical.sides raw.gr).2.2
      rw [Nat.pow_two] at top
      rw [←Nat.mul_self_le_mul_self_iff]
      refine Nat.le_trans good.1 (Nat.le_trans (Nat.mul_le_mul b top) ?_)
      rw [show D'*a.1.length*(D'*a.1.length)=D'*D'*(a.1.length*a.1.length) by ac_rfl]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_self _)
    · have c₀ : C≤D' := by unfold C D' increase;omega
      exact Nat.le_trans size (Nat.mul_le_mul_right _ c₀)
    have lo := Nat.mul_self_le_mul_self size
    rw [show C*r*(C*r)=C*C*(r*r) by ac_rfl] at lo
    refine Nat.le_trans lo (Nat.le_trans (Nat.mul_le_mul_left _ good.1) ?_)
    rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    unfold C D' increase
    omega
  refine ⟨F,pa,Nat.lt_of_lt_of_le pd b,q,ambient.th,g.compiled event grid clean,?_,
    Nat.le_trans hit (Nat.mul_le_mul b lift),ok,?_,?_,?_,?_⟩
  · exact fun a m=>⟨(active a m).1,(active a m).2.1⟩
  · intro e u f v
    have p := near e u f v
    have k := Nat.mul_le_mul_right S.length b
    change Near (D'*S.length) _ _
    unfold Near Close at *
    omega
  · exact fun a m=>(active a m).2.2.1
  · exact fun a m=>(active a m).2.2.2.1
  exact fun a m=>(active a m).2.2.2.2

/-- Target for two nested freezes, stripped of arithmetic, palette
tests, charts and the proof of their compatibility. All coordinates
here are *actual* ones on an input sample. -/
def Reservoir (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧ ∀N₀:Nat,∃r:Nat,N₀≤r ∧ 0<r ∧ ∀N:Nat,
    ∃i:Nat,N≤i ∧ ∃s S:List V,∃t P:List (Quad V),∃x y:V→K,∃Z:Quad V→K×K,
      π i s t x ∧ Raw s t x y Z (A:K) ∧ S⊆s ∧ P⊆t ∧ N≤S.length ∧
      Raw S P x y Z (A:K) ∧ P≠[] ∧ (∀e∈P,AtMark s t x y Z (A:K) H e) ∧
      (∀e∈P,∀f∈P,Near (D*S.length) (post s t x y Z e) (post s t x y Z f)) ∧
      ∃k':Nat,∃piles:Point→List (Piece V),
        Districts s P (zone s t x y Z r) x y Z A H d k' r piles ∧
        S.length*S.length ≤ D*(stock P (zone s t x y Z r) piles (qualifying S P x y Z r D)).length

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Reservoir.receipt {π:Motion.Beacon.Sample V K} (v:Reservoir π) : Receipt π := by
  obtain ⟨A,H,D,d,pa,pd,ps,o⟩ := v
  refine ⟨A,H,increase A H D,d,ps,?_⟩
  intro m
  obtain ⟨r,n,pr,z⟩ := o m
  refine ⟨r,n,?_⟩
  intro N
  obtain ⟨i,l,s,S,t,P,x,y,Z,source,raw,u,v,h,q,nz,good,close,_,_,district,hit⟩ := z N
  obtain ⟨F,b⟩ := district_bundle raw pa q good pd close nz pr district hit
  exact ⟨i,l,s,S,t,P,x,y,Z,F,source,u,v,h,b⟩

theorem opening_of_reservoir
    (v:∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Reservoir π) :
    OpeningOne V K :=
  fun R D a b π p=>(v R D a b π p).receipt.satisfies

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.district_bundle
#print axioms Aperture101.Burst.Meter.Receipt.satisfies
#print axioms Aperture101.Burst.Meter.opening_of_reservoir

import PaletteRescue101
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

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

structure Sisters (s:List V) (t:List (Quad V)) (x y:V→K)
    (Z:Quad V→K×K) (A H:Nat) (l:List I) (labels:I→List V) (marks:I→List (Quad V)) : Prop where
  true_chart : Raw s t x y Z (A:K)
  positive : 0<A
  rows : (l.flatMap marks).Nodup
  roster : (l.flatMap labels).Nodup
  raw : ∀i∈l,Raw (labels i) (marks i) x y Z (A:K)
  sub : ∀i∈l,(marks i).Sublist t
  good : ∀i∈l,∀e∈marks i,AtMark s t x y Z (A:K) H e

def roll (s:List V) (c:Quad V→Point) (marks:I→List (Quad V))
    (p:Point) (i:I) := support s (block (marks i) c p)

def open_at (p:Point) (cuts:I→Point→List (Piece V))
    (take:I→Piece V→Prop) (i:I) := part (cuts i p) (take i)

theorem flat_sub {A B:Type} (l:List A) (f g:A→List B)
    (u:∀i∈l,f i ⊆ g i) : l.flatMap f ⊆ l.flatMap g := by
  intro b h
  obtain ⟨i,m,n⟩:=List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨_,m,u _ m n⟩

theorem flat_clean {A B:Type} (l:List A) (f g:A→List B)
    (a:(l.flatMap g).Nodup) (b:∀i∈l,(f i).Nodup)
    (u:∀i∈l,f i ⊆ g i) : (l.flatMap f).Nodup := by
  induction l with
  | nil=>simp
  | cons i l ih=>
    rw [List.flatMap_cons,List.nodup_append] at a ⊢
    have v := fun (j:A) (m:j∈l)=>u j (List.mem_cons.mpr (.inr m))
    refine ⟨b _ List.mem_cons_self,ih a.2.1 (fun _ m=>b _ (List.mem_cons.mpr (.inr m))) v,?_⟩
    exact fun _ j _ k=>a.2.2 _ (u _ List.mem_cons_self j) _ (flat_sub l _ _ v k)

theorem all_length {A B:Type} (l:List A) (f:A→List B) :
    (l.flatMap f).length=mass l (fun i=>(f i).length) := by
  induction l with
  | nil=>simp [mass_nil]
  | cons a l ih=>rw [List.flatMap_cons,List.length_append,ih,mass_cons]

theorem score_sq {A:Type} (l:List A) (f:A→Nat) :
    mass l (fun i=>f i*f i)≤mass l f*mass l f := by
  induction l with
  | nil=>simp [mass_nil]
  | cons a l ih=>
    rw [mass_cons,mass_cons,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sisters.onsheet (v:Sisters s t x y Z A H l labels marks) (p:Point)
    (c:Quad V→Point) : ∀i∈l,roll s c marks p i ⊆ labels i := by
  intro i m j n
  obtain ⟨_,e,z,g⟩:=mem.mp n
  exact incident_mem (v.raw _ m).gr (mem.mp z).1 g

theorem Sisters.union_bound (v:Sisters s t x y Z A H l labels marks)
    (p:Point) (hr:0<r) :
    mass l (fun i=>(roll s (zone s t x y Z r) marks p i).length) ≤ budget A H*r := by
  let c:=zone s t x y Z r
  let M:=roll s c marks p
  let Q:=part t (fun e=>e∈l.flatMap marks ∧ c e=p)
  have clean : (l.flatMap M).Nodup :=
    flat_clean _ _ _ v.roster (fun _ _=>cell v.true_chart.gr.nv) (v.onsheet p c)
  have all : l.flatMap M ⊆ support s Q := by
    intro j m
    obtain ⟨i,h,n⟩:=List.mem_flatMap.mp m
    obtain ⟨u,e,b,k⟩:=mem.mp n
    obtain ⟨z,w⟩:=mem.mp b
    have b' : e∈Q := mem.mpr ⟨(v.sub _ h).subset z,List.mem_flatMap.mpr ⟨i,h,z⟩,w⟩
    exact mem.mpr ⟨u,e,b',k⟩
  have good : ∀e∈Q,AtMark s t x y Z (A:K) H e := by
    intro e m
    obtain ⟨i,w,g⟩:=List.mem_flatMap.mp (mem.mp m).2.1
    exact v.good _ w _ g
  have z : Q.Sublist t := List.filter_sublist
  have g := (cell_sections v.true_chart v.positive z good r hr (fun _ a _ b=>
    slot_diameter r hr ((mem.mp a).2.2.trans (mem.mp b).2.2.symm)) 1 1 (by decide)).1
  rw [←all_length]
  exact Nat.le_trans (clean.length_le_of_subset all) g

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sisters.daughters (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) c x y Z A H d k' r (cuts i))
    (p:Point) (take:I→Piece V→Prop) :
    Sisters s t x y Z A H (l.flatMap (open_at p cuts take)) Prod.fst Prod.snd ∧
      ∀a∈l.flatMap (open_at p cuts take),
        Strong a.1 a.2 d ∧ k'<a.1.length ∧ (∀i∈a.1,Used a.2 i) ∧
        (∀e∈a.2,c e=p) ∧ ∃i∈l,take i a ∧ a.1⊆labels i ∧ a.2.Sublist (marks i) := by
  let F:=open_at p cuts take
  have guest (i:I) (m:i∈l) (a:Piece V) (b:a∈F i) :=
    ((g _ m).cut p).guests _ (mem.mp b).1
  have rows (i:I) (m:i∈l) (a:Piece V) (b:a∈F i) : a.2.Sublist (marks i) :=
    (guest i m a b).2.trans List.filter_sublist
  have labs (i:I) (m:i∈l) (a:Piece V) (b:a∈F i) : a.1⊆labels i :=
    (guest i m a b).1.subset.trans (v.onsheet p c i m)
  refine ⟨⟨v.true_chart,v.positive,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [List.flatMap_assoc]
    apply flat_clean l _ marks v.rows
    · exact fun i m=>(occupancy _ _ _).nodup (((g _ m).cut p).marks)
    intro i m e h
    obtain ⟨a,w,z⟩:=List.mem_flatMap.mp h
    exact (rows _ m _ w).subset z
  · rw [List.flatMap_assoc]
    apply flat_clean l _ labels v.roster
    · exact fun i m=>(occupancy _ _ _).nodup (((g _ m).cut p).labels)
    intro i m e h
    obtain ⟨a,w,z⟩:=List.mem_flatMap.mp h
    exact (labs _ m _ w) z
  · intro a h
    obtain ⟨i,m,b⟩:=List.mem_flatMap.mp h
    exact (((g _ m).cut p).clean _ (mem.mp b).1).1
  · intro a h
    obtain ⟨i,m,b⟩:=List.mem_flatMap.mp h
    exact (rows _ m _ b).trans (v.sub _ m)
  · intro a h e z
    obtain ⟨i,m,b⟩:=List.mem_flatMap.mp h
    exact v.good _ m _ ((rows _ m _ b).subset z)
  intro a h
  obtain ⟨i,m,b⟩:=List.mem_flatMap.mp h
  have z:=((g _ m).cut p)
  have u:=(mem.mp b).1
  exact ⟨(z.clean _ u).2,(z.active _ u).1,(z.active _ u).2,
    fun _ m=>(mem.mp ((z.guests _ u).2.subset m)).2,
    _,m,(mem.mp b).2,labs _ m _ b,rows _ m _ b⟩

def cell_input (l:List I) (price:I→Nat) (marks:I→List (Quad V)) (c:Quad V→Point)
    (p:Point) := mass l fun i=>price i*(block (marks i) c p).length

def cell_credit (l:List I) (price:I→Nat)
    (cuts:I→Point→List (Piece V)) (take:I→Piece V→Prop) (p:Point) :=
  mass l fun i=>price i*picked (cuts i) (take i) p

def cell_scrap (l:List I) (cuts:I→Point→List (Piece V))
    (take:I→Piece V→Prop) (p:Point) :=
  mass l fun i=>picked (cuts i) (fun a=>¬take i a) p

theorem picked_split (piles:Point→List (Piece V)) (p:Point) (event:Piece V→Prop) :
    ((piles p).flatMap Prod.snd).length =
      picked piles event p + picked piles (fun a=>¬event a) p := by
  unfold picked
  generalize piles p = F
  induction F with
  | nil=>simp [part]
  | cons a l ih=>
    by_cases h:event a
    · simp [part,h,List.flatMap_cons] at *
      omega
    simp [part,h,List.flatMap_cons] at *
    omega

theorem stamp_charge (cost gain ℓ price scrap W d k':Nat)
    (p:2*d*cost ≤ 2*d*(gain+scrap)+ℓ*ℓ+2*d*k'*ℓ)
    (b:price≤W) :
    2*d*(price*cost) ≤ 2*d*(price*gain)+W*(ℓ*ℓ+2*d*k'*ℓ+2*d*scrap) := by
  have h:=Nat.mul_le_mul_left price p
  have w:=Nat.mul_le_mul_right (ℓ*ℓ+2*d*k'*ℓ+2*d*scrap) b
  rw [show price*(2*d*(gain+scrap)+ℓ*ℓ+2*d*k'*ℓ)=
      2*d*(price*gain)+price*(ℓ*ℓ+2*d*k'*ℓ+2*d*scrap) by
        simp only [Nat.mul_add];ac_rfl,
      show price*(2*d*cost)=2*d*(price*cost) by ac_rfl] at h
  exact Nat.le_trans h (Nat.add_le_add_left w _)

def overhead (A H d k' r :Nat) := budget A H*r*(budget A H*r)+2*d*k'*(budget A H*r)

/-- The cost per stamp square has no extra factor for the number of
sheets. Prices may include a one-step increase for one designated sheet. -/
theorem Sisters.local_cost (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (hr:0<r) (p:Point) (take:I→Piece V→Prop)
    (b:∀i∈l,price i≤W) :
    2*d*cell_input l price marks (zone s t x y Z r) p ≤ 2*d*cell_credit l price cuts take p +
      W*(overhead A H d k' r + 2*d*cell_scrap l cuts take p) := by
  let c:=zone s t x y Z r
  let n:=fun i=>(roll s c marks p i).length
  have ub : mass l n≤budget A H*r := v.union_bound p hr
  have bound : mass l (fun i=>n i*n i+2*d*k'*n i) ≤ overhead A H d k' r := by
    rw [aggregate,factoring l n]
    exact Nat.add_le_add (Nat.le_trans (score_sq l n) (Nat.mul_self_le_mul_self ub))
      (Nat.mul_le_mul_left _ ub)
  have tick : mass l (fun i=>2*d*(price i*(block (marks i) c p).length)) ≤
      mass l (fun i=>2*d*(price i*picked (cuts i) (take i) p)+
        W*(n i*n i+2*d*k'*n i+2*d*picked (cuts i) (fun a=>¬take i a) p)) := by
    apply mass_mono
    intro i m
    have a:=((g i m).cut p).cost
    rw [picked_split _ _ (take i)] at a
    exact stamp_charge _ _ _ _ _ _ _ _ a (b i m)
  rw [aggregate, factoring, factoring,
    factoring l _ W,
    aggregate l (fun i=>n i*n i+2*d*k'*n i), factoring l _ (2*d)] at tick
  exact Nat.le_trans tick
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)) _)

def parent_credit (l:List I) (price:I→Nat) (marks:I→List (Quad V)) :=
  mass l (fun i=>price i*(marks i).length)

theorem whole_bill (l:List I) (price:I→Nat) (marks:I→List (Quad V))
    (c:Quad V→Point) (grid:List Point) (all:∀i∈l,∀e∈marks i,c e∈grid) :
    parent_credit l price marks ≤ mass grid (cell_input l price marks c) := by
  unfold cell_input
  rw [Harvest.flip]
  apply mass_mono
  intro i m
  rw [factoring]
  apply Nat.mul_le_mul_left
  have z : mass (marks i) (fun _=>1) ≤ mass (marks i) (fun e=>mass grid (fun p=>tick (c e=p))) := by
    apply mass_mono
    intro e h
    rw [Harvest.mtick]
    exact List.length_pos_of_mem (mem.mpr ⟨all _ m _ h,rfl⟩)
  rw [mass_const,Nat.mul_one,Harvest.flip] at z
  simp only [Harvest.mtick] at z
  exact z

theorem Sisters.grid_credit (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (hr:0<r) (grid:List Point)
    (all:∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid)
    (take:I→Piece V→Prop) (b:∀i∈l,price i≤W) :
    2*d*parent_credit l price marks ≤ 2*d*mass grid (cell_credit l price cuts take) +
      W*(grid.length*overhead A H d k' r + 2*d*mass grid (cell_scrap l cuts take)) := by
  have a := whole_bill l price marks _ grid all
  have j := mass_mono (s:=grid) (fun p _=>v.local_cost g hr p take b)
  rw [aggregate, factoring, factoring,
      factoring grid _ W, aggregate, mass_const grid (overhead A H d k' r),
      factoring grid _ (2*d)] at j
  exact Nat.le_trans (Nat.mul_le_mul_left _ a) j

theorem Sisters.best (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (hr:0<r) (grid:List Point) (nz:grid≠[])
    (all:∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid)
    (take:I→Piece V→Prop) (b:∀i∈l,price i≤W) :
    ∃p∈grid, 2*d*parent_credit l price marks ≤
      2*d*(grid.length*cell_credit l price cuts take p) +
      W*(grid.length*overhead A H d k' r + 2*d*mass grid (cell_scrap l cuts take)) := by
  obtain ⟨p,h,i⟩:=Radar.high nz (cell_credit l price cuts take)
  have x:=mass_mono i
  rw [mass_const] at x
  exact ⟨p,h,Nat.le_trans (v.grid_credit g hr grid all take b)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ x) _)⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Sisters.daughters
#print axioms Aperture101.Burst.Meter.Sisters.grid_credit
#print axioms Aperture101.Burst.Meter.Sisters.best

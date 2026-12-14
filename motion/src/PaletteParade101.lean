import PaletteFounders101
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

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)


/-- The actual mother table, and the children singled out by the comparison.
The latter need not satisfy any rigidity assumption at this point. -/
structure Ridgeway (V K:Type) where
  S : List V
  P : List (Quad V)
  x : V→K
  y : V→K
  Z : Quad V→K×K
  hot : Piece V→Prop

variable {π:Motion.Beacon.Sample V K} {F₀:Ridgeway V K}

def Parked (π:Motion.Beacon.Sample V K) (A H D d r N:Nat) (f:Ridgeway V K) : Prop :=
  N ≤ f.S.length ∧ ∃i:Nat,N≤i ∧ ∃s:List V,∃t:List (Quad V),
    π i s t f.x ∧ Raw s t f.x f.y f.Z (A:K) ∧ f.S⊆s ∧ f.P⊆t ∧
    Raw f.S f.P f.x f.y f.Z (A:K) ∧ f.P≠[] ∧
    (∀e∈f.P,AtMark s t f.x f.y f.Z (A:K) H e) ∧
    (∀e∈f.P,∀g∈f.P,Near (D*f.S.length)
      (post s t f.x f.y f.Z e) (post s t f.x f.y f.Z g)) ∧
    ∃k':Nat,∃piles:Point→List (Piece V),
      Districts s f.P (zone s t f.x f.y f.Z r) f.x f.y f.Z A H d k' r piles ∧
      ∃grid:List Point,grid.Nodup ∧
      (∀p∈grid,∀a∈piles p,f.hot a → r*r≤D*a.2.length) ∧
      f.S.length*f.S.length ≤ D*mass grid (picked piles f.hot)

def Accepted (f:Ridgeway V K) (a:Piece V) : Prop :=
  Full a.2 f.x f.y f.Z ∧ Echoes f.S f.P a.1 a.2 f.x

theorem picked_le {event' : Piece V→Prop} {p:Point}
    (clean:((piles p).flatMap Prod.snd).Nodup)
    (accept : ∀a∈piles p,event a→event' a) :
    picked piles event p ≤ picked piles event' p := by
  refine List.Nodup.length_le_of_subset ((occupancy _ _ _).nodup clean) ?_
  intro e v
  obtain ⟨a,u,m⟩:=List.mem_flatMap.mp v
  obtain ⟨j,h⟩:=mem.mp u
  exact List.mem_flatMap.mpr ⟨a,mem.mpr ⟨j,accept _ j h⟩,m⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Parked.upgrade (u:Parked π A H D d r N F₀)
    (yes:∀a,F₀.hot a→Accepted F₀ a) :
    ∃i:Nat,N≤i ∧ ∃s:List V,∃t:List (Quad V),
      π i s t F₀.x ∧ Raw s t F₀.x F₀.y F₀.Z (A:K) ∧ F₀.S⊆s ∧ F₀.P⊆t ∧
      N≤F₀.S.length ∧ Raw F₀.S F₀.P F₀.x F₀.y F₀.Z (A:K) ∧ F₀.P≠[] ∧
      (∀e∈F₀.P,AtMark s t F₀.x F₀.y F₀.Z (A:K) H e) ∧
      (∀e∈F₀.P,∀g∈F₀.P,Near (D*F₀.S.length)
        (post s t F₀.x F₀.y F₀.Z e) (post s t F₀.x F₀.y F₀.Z g)) ∧
      Witness s F₀.S t F₀.P F₀.x F₀.y F₀.Z A H d r D := by
  obtain ⟨q,i,n,s,t,pi,a,sub,p,u,v,g,w,k,b,h,grid,clean,big,credit⟩:=u
  refine ⟨i,n,s,t,pi,a,sub,p,q,u,v,g,w,k,b,h,?_⟩
  apply Nat.le_trans credit
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (h.spend_picked _ _ clean)
  apply mass_mono
  intro p r
  exact picked_le (h.cut p).marks (fun a j e=>⟨big _ r a j e,yes a e⟩)

variable {line:Nat→Ridgeway V K}

/-- One successful visit anywhere in an arbitrarily chosen hot tail.
No common approximation radius is requested. -/
def Hits (line:Nat→Ridgeway V K) : Prop :=
  ∀b:Nat,∀a:Nat→Piece V,(∀j,(line (b+j)).hot (a j)) →
    ∃j,Accepted (line (b+j)) (a j)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Hits.simultaneous (h:Hits line) (b:Nat) :
    ∃j, b≤j ∧ ∀a,(line j).hot a→Accepted (line j) a := by
  apply Classical.byContradiction
  intro no
  have v (j:Nat) : ∃a,(line (b+j)).hot a ∧ ¬Accepted (line (b+j)) a := by
    apply Classical.byContradiction
    exact fun fail => no ⟨b+j,Nat.le_add_right _ _,fun a u=>
      Classical.byContradiction (fun z=>fail ⟨a,u,z⟩)⟩
  obtain ⟨j,y⟩:=h b (fun i=>choose (v i)) (fun i=>(choose_spec (v i)).1)
  exact (choose_spec (v j)).2 y

/-- Large fixed side first, then arbitrarily large actual mother sheets. -/
def Parade (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧
    ∀N₀:Nat,∃r:Nat,N₀≤r ∧ 0<r ∧ ∃line:Nat→Ridgeway V K,
      (∀N,Parked π A H D d r N (line N)) ∧ Hits line

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Parade.reservoir (h:Parade π):Reservoir π:=by
  obtain ⟨A,H,D,d,a,b,c,v⟩:=h
  refine ⟨A,H,D,d,a,b,c,?_⟩
  intro N₀
  obtain ⟨r,j,w,line,q,u⟩:=v N₀
  refine ⟨r,j,w,?_⟩
  intro N
  obtain ⟨m,n,x⟩:=u.simultaneous N
  obtain ⟨i,l,s,t,e,f,k,g,p,z⟩ := (q m).upgrade x
  exact ⟨i,Nat.le_trans n l,s,_,t,_,_,_,_,e,f,k,g,Nat.le_trans n p,z⟩

theorem opening_of_parade
    (v:∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Parade π) :
    OpeningOne V K :=
  opening_of_reservoir (fun R D a b π p=>(v R D a b π p).reservoir)

def highest (grid:List Point) (piles:Point→List (Piece V)) (event:Piece V→Prop)
    (score:Point→Nat) (W gap r throttle:Nat) (a:Piece V) : Prop :=
  event a ∧ r*r ≤ throttle*throttle*a.2.length ∧
    ∃p∈grid,a∈piles p ∧ debt score W p < gap

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.award (g:Districts s P c x y Z A H d k' r piles)
    (score:Point→Nat) (p:0<gap) (q:0<throttle)
    (average:grid.length*W ≤ mass grid score + grid.length*fee)
    (ceiling:∀p∈grid,score p ≤ W)
    (big:S.length*S.length ≤ cost*mass grid (picked piles event))
    (thin:4*cost*(grid.length*(r*(budget A H*r))) ≤ throttle*(S.length*S.length))
    (rare:4*cost*(((budget A H*r)*(budget A H*r))*(grid.length*fee)) ≤ gap*(S.length*S.length))
    (bd:2*cost≤D) :
    S.length*S.length ≤ D*mass grid (picked piles (highest grid piles event score W gap r throttle)) := by
  let take := highest grid piles event score W gap r throttle
  have h := debt_identity _ _ ceiling
  have b : mass grid (debt score W)≤grid.length*fee := by omega
  have bill := grid_cost grid event take piles score (W:=W) (Λ:=gap) (ρ:=throttle)
    (u:=budget A H) (r:=r) (fun i m=>g.local_bill _ score (fun a u w e f=>
      ⟨e,f,i,m,w,a⟩))
  refine Nat.le_trans (balance_grid _ _ _ _ _ _ _ (Nat.mul_pos p q) big bill ?_ ?_)
    (Nat.mul_le_mul_right _ bd)
  · have n := Nat.mul_le_mul_left gap thin
    rw [show 4 * cost * (grid.length * (gap * (r * (budget A H * r)))) =
        gap*(4*cost*(grid.length*(r*(budget A H*r)))) by ac_rfl, Nat.mul_assoc gap throttle]
    exact n
  · have n := Nat.mul_le_mul_left throttle rare
    rw [show 4*cost*(throttle*((budget A H*r)*(budget A H*r))*mass grid (debt score W)) =
      throttle*(4*cost*(((budget A H*r)*(budget A H*r))*mass grid (debt score W))) by ac_rfl,
      show gap*throttle*(S.length*S.length) = throttle*(gap*(S.length*S.length)) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))) n

/-- Finite high-score selector. The bound and average are per square
in the common grid of all parents. No hypothesis on the rank or on
the rigidity of a true or limiting child is used in this estimate. -/
theorem Sisters.high
    (v:Sisters s t x y Z A H l labels marks) (hr:0<r) (hd:0<d)
    (mother:z₀∈l) (subset:labels z₀⊆s) (nz:marks z₀≠[])
    (width:Spread s t x y Z l marks (D*(labels z₀).length))
    (cut:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (all:∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid)
    (clean:grid.Nodup) (positive:0<gap ∧ 0<throttle)
    (cap:∀i∈l,price i≤W)
    (start:2*d*(grid.length*target)+W*penalty l cuts take grid A H d k' r ≤
      2*d*parent_credit l price marks+2*d*(grid.length*fee))
    (big:2*d*((labels z₀).length*(labels z₀).length)+cost*penalty l cuts take grid A H d k' r ≤
      cost*(2*d*(marks z₀).length))
    (thin:4*cost*(grid.length*(r*(budget A H*r))) ≤ throttle*((labels z₀).length*(labels z₀).length))
    (rare:4*cost*(((budget A H*r)*(budget A H*r))*(grid.length*fee)) ≤ gap*((labels z₀).length*(labels z₀).length))
    (budgeted:throttle*throttle≤D ∧ 2*cost≤D)
    (ceiling:∀p∈grid,cell_credit l price cuts take p ≤ target)
    (src:∃i:Nat,N≤i ∧ π i s t x) (large:N≤(labels z₀).length) :
    Parked π A H D d r N ⟨labels z₀,marks z₀,x,y,Z,
      highest grid (cuts z₀) (take z₀) (cell_credit l price cuts take) target gap r throttle⟩ := by
  obtain ⟨i,j,u⟩:=src
  refine ⟨large,i,j,s,t,u,v.true_chart,subset,(v.sub _ mother).subset,
    v.raw _ mother,nz,v.good _ mother,?_,k',cuts z₀,cut _ mother,grid,clean,?_,?_⟩
  · exact fun _ m _ n=>width _ (List.mem_flatMap.mpr ⟨_,mother,m⟩)
      _ (List.mem_flatMap.mpr ⟨_,mother,n⟩)
  · exact fun _ _ _ _ h=>Nat.le_trans h.2.1 (Nat.mul_le_mul_right _ budgeted.1)
  apply (cut _ mother).award _ positive.1 positive.2 _ ceiling _ thin rare budgeted.2
  · have x:=v.grid_credit cut hr grid all take cap
    unfold penalty at start
    apply Nat.le_of_mul_le_mul_left (c:=2*d) _ (by omega)
    rw [Nat.mul_add]
    omega
  have z:=Nat.mul_le_mul_left cost (v.one_grid cut hr grid all take mother)
  rw [Nat.mul_add,
    show cost*(2*d*mass grid (picked (cuts z₀) (take z₀)))=
      2*d*(cost*mass grid (picked (cuts z₀) (take z₀))) by ac_rfl] at z
  apply Nat.le_of_mul_le_mul_left (c:=2*d) _ (by omega)
  omega

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Districts.award
#print axioms Aperture101.Burst.Meter.Sisters.high
#print axioms Aperture101.Burst.Meter.opening_of_parade

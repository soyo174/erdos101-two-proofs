import PaletteSisters101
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

theorem one_share (l:List I) (f:I→Nat) (a:I) (u:a∈l) : f a≤mass l f := by
  induction l with
  | nil=>simp at u
  | cons i l ih=>
    rw [mass_cons]
    rcases List.mem_cons.mp u with rfl|h
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sisters.singleton (v:Sisters s t x y Z A H l labels marks)
    (m:z₀∈l) : Sisters s t x y Z A H [z₀] labels marks := by
  refine ⟨v.true_chart,v.positive,?_,?_,?_,?_,?_⟩
  · simpa using (v.raw _ m).gr.nd
  · simpa using (v.raw _ m).gr.nv
  · simpa using v.raw _ m
  · simpa using v.sub _ m
  simpa using v.good _ m

def penalty (l:List I) (cuts:I→Point→List (Piece V))
    (take:I→Piece V→Prop) (grid:List Point) (A H d k' r:Nat) :=
  grid.length*overhead A H d k' r + 2*d*mass grid (cell_scrap l cuts take)

theorem Sisters.one_grid (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (hr:0<r) (grid:List Point)
    (all:∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid)
    (take:I→Piece V→Prop) (m:z₀∈l) :
    2*d*(marks z₀).length ≤ 2*d*mass grid (picked (cuts z₀) (take z₀)) +
      penalty l cuts take grid A H d k' r := by
  let b:I→Nat := fun _ =>1
  have a := (v.singleton m).grid_credit
    (cuts:=cuts) (fun i h=>(List.mem_singleton.mp h).symm ▸ g _ m)
    hr grid (fun i h=>(List.mem_singleton.mp h).symm ▸ all _ m) take
    (price:=b) (W:=1) (fun _ _=>Nat.le_refl _)
  have x : cell_credit [z₀] b cuts take = picked (cuts z₀) (take z₀) := by
    funext i; simp [cell_credit,mass_cons,mass_nil,b]
  have y : cell_scrap [z₀] cuts take =
      fun i=>picked (cuts z₀) (fun a=>¬take z₀ a) i := by
    funext i; simp [cell_scrap,mass_cons,mass_nil]
  rw [x,y] at a
  simp only [parent_credit,b,mass_cons,mass_nil,Nat.add_zero,Nat.one_mul] at a
  unfold penalty cell_scrap
  refine Nat.le_trans a (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (mass_mono ?_)) _) _)
  intro p _
  exact one_share l (fun i=>picked (cuts i) (fun a=>¬take i a) p) z₀ m

structure Harvestable (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (A H d r D:Nat)
    (l:List I) (labels:I→List V) (marks:I→List (Quad V)) (z₀:I)
    (cuts:I→Point→List (Piece V)) (grid:List Point)
    (price:I→Nat) (take:I→Piece V→Prop)
    (k' W target gap fee throttle cost:Nat) : Prop where
  sources : Sisters s t x y Z A H l labels marks
  mother : z₀∈l
  subset : labels z₀ ⊆ s
  present : marks z₀ ≠ []
  width : ∀e∈marks z₀,∀f∈marks z₀,Near (D*(labels z₀).length)
    (post s t x y Z e) (post s t x y Z f)
  cut : ∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i)
  range : ∀i∈l,∀e∈marks i,zone s t x y Z r e∈grid
  gridset : grid.Nodup
  positive : 0<gap ∧ 0<throttle
  cap : ∀i∈l,price i≤W
  start : 2*d*(grid.length*target)+W*penalty l cuts take grid A H d k' r ≤
    2*d*parent_credit l price marks+2*d*(grid.length*fee)
  big : 2*d*((labels z₀).length*(labels z₀).length)+cost*penalty l cuts take grid A H d k' r ≤
    cost*(2*d*(marks z₀).length)
  thin : 4*cost*(grid.length*(r*(budget A H*r))) ≤ throttle*((labels z₀).length*(labels z₀).length)
  rare : 4*cost*(((budget A H*r)*(budget A H*r))*(grid.length*fee)) ≤
    gap*((labels z₀).length*(labels z₀).length)
  budgeted : throttle*throttle≤D ∧ 2*cost≤D
  ceiling : ∀p∈grid,cell_credit l price cuts take p ≤ target
  stable : ∀p∈grid,debt (cell_credit l price cuts take) target p < gap →
    ∀a∈cuts z₀ p,take z₀ a → r*r ≤ throttle*throttle*a.2.length →
    Full a.2 x y Z ∧ Echoes (labels z₀) (marks z₀) a.1 a.2 x

theorem Harvestable.pays
    (q:Harvestable s t x y Z A H d r D l labels marks z₀ cuts grid price take
      k' W target gap fee throttle cost)
    (hr:0<r) (hd:0<d) :
    Boom s (labels z₀) t (marks z₀) x y Z A H d r D k' (cuts z₀)
      grid (cell_credit l price cuts take) (take z₀) target gap fee throttle cost := by
  refine ⟨q.cut _ q.mother,q.gridset,q.positive,?_,q.ceiling,?_,q.thin,q.rare,q.budgeted,q.stable⟩
  · have v:=q.sources.grid_credit q.cut hr grid q.range take q.cap
    have w:=q.start
    unfold penalty at w
    apply Nat.le_of_mul_le_mul_left (c:=2*d) _ (by omega)
    rw [Nat.mul_add]
    omega
  have v:=Nat.mul_le_mul_left cost (q.sources.one_grid q.cut hr grid q.range take q.mother)
  rw [Nat.mul_add,
    show cost*(2*d*mass grid (picked (cuts z₀) (take z₀)))=
      2*d*(cost*mass grid (picked (cuts z₀) (take z₀))) by ac_rfl] at v
  have w:=q.big
  apply Nat.le_of_mul_le_mul_left (c:=2*d) _ (by omega)
  omega

def Sprout (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧ ∀N₀:Nat,∃r:Nat,N₀≤r ∧ 0<r ∧ ∀N:Nat,
    ∃i:Nat,N≤i ∧ ∃s:List V,∃t:List (Quad V),∃x y:V→K,∃Z:Quad V→K×K,π i s t x ∧
    ∃I:Type,∃l:List I,∃labels:I→List V,∃marks:I→List (Quad V),∃z₀:I,
      N≤(labels z₀).length ∧
      ∃cuts:I→Point→List (Piece V),∃grid:List Point,
      ∃price:I→Nat,∃take:I→Piece V→Prop, ∃k' W target gap fee throttle cost:Nat,
        Harvestable s t x y Z A H d r D l labels marks z₀ cuts grid price take
          k' W target gap fee throttle cost

theorem Sprout.reservoir {π:Motion.Beacon.Sample V K} (u:Sprout π) : Reservoir π := by
  obtain ⟨A,H,D,d,a,b,hd,h⟩ := u
  refine ⟨A,H,D,d,a,b,hd,?_⟩
  intro n
  obtain ⟨r,m,hr,p⟩ := h n
  refine ⟨r,m,hr,?_⟩
  intro N
  obtain ⟨i,ni,s,t,x,y,Z,src,I,l,L,M,z,j,_,_,_,_,_,_,_,_,_,_,_,q⟩ := p N
  have v:=q.sources
  have hit:=(q.pays hr hd).witness
  exact ⟨i,ni,s,L z,t,M z,x,y,Z,src,v.true_chart,q.subset,(v.sub _ q.mother).subset,
    j,v.raw _ q.mother,q.present,v.good _ q.mother,q.width,hit⟩

theorem opening_of_sprout
    (v:∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Sprout π) :
    OpeningOne V K :=
  opening_of_reservoir (fun R D a b π p=>(v R D a b π p).reservoir)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Harvestable.pays
#print axioms Aperture101.Burst.Meter.opening_of_sprout

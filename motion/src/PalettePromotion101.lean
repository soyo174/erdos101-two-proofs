import PaletteCapture101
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


variable {π:Motion.Beacon.Sample V K} {F₀:Ridgeway V K} {line:Nat→Ridgeway V K}
open Motion.Foyer (Accurate Spike)
open Motion.Beacon (rename)
open Motion.Ridge.Hull (Chart Size move)
open Array101.Harp (Scalar Key)
open Array101.Chime (hub)

open Germ (Ultra Follows bounded)
open Motion.Foyer (Reads Enough Proto)
variable {α:Ultra} {a₀:Nat→Piece V} {q₀:Mold K}
  {φ:Nat→Nat→V} {d₀:Nat→K} {Y:Nat→V→K} {w:Nat→Quad V→K×K}
  {l₀:List Nat} {t₀:List (Quad Nat)}

/-- A finite pattern after taking the joint coordinate limits. It is
deliberate that only the limiting chart and not Raw is requested. -/
structure Still (A:Nat) (α:Ultra) (line:Nat→Ridgeway V K) (a₀:Nat→Piece V)
    (φ:Nat→Nat→V) (q:Mold K) : Prop where
  photo : ∃d₀ Y w, Pattern A α line a₀ q.s q.t φ d₀ Y w ∧ Limits α line φ Y w q
  chart : Chart q.s q.t q.X q.Y q.W

theorem shutter (cp:Supremum K) (α:Ultra) (a:0<A) (dd:D<r)
    (nc:∀j,Native A H D d r (line j) (a₀ j)) :
    ∃φ q,Still A α line a₀ φ q := by
  obtain ⟨l,t,φ,d,Y,w,h⟩:=capture α a dd nc
  obtain ⟨q,p,g,m,k⟩:=h.tight cp
  exact ⟨φ,q,⟨d,Y,w,by rw [p,g];exact h,m⟩,k⟩

/-- The only comparisons made on a still. The last rank is that of
limits of genuine mother columns restricted to the chosen pattern. -/
def Ripe (α:Ultra) (line:Nat→Ridgeway V K) (φ:Nat→Nat→V) (q:Mold K) : Prop :=
  Full q.t q.X q.Y q.W ∧
  α.p (fun j=>Array101.Chime.depth (line j).S (line j).P (line j).x ≤
      Array101.Chime.depth q.s q.t q.X) ∧
  Enough q.s (Proto α q.s φ (fun j=>(line j).P) (fun j=>(line j).x))
      (Array101.Chime.depth q.s q.t q.X)

theorem Still.realize (cp:Supremum K)
    (nc:∀j,Native A H D d r (line j) (a₀ j))
    (still:Still A α line a₀ φ q₀)
    (ripe:Ripe α line φ q₀) :
    α.p (fun j=>Accepted (line j) (a₀ j)) := by
  obtain ⟨⟨d₀,Y,w,p,u,v,_⟩,c⟩:=still
  have b:α.p (fun j=>Motion.Foyer.Sample q₀.s q₀.t (φ j)
      (line j).S (line j).P (line j).x (Y j) (line j).y (w j)
      (line j).Z (A:K) (d₀ j) (Array101.Chime.depth q₀.s q₀.t q₀.X)) := by
    apply α.more (α.both p.decoded (α.both p.genuine ripe.2.1))
    rintro j ⟨⟨exactMap,same⟩,g,le⟩
    have h:=(nc j).1
    have f:=(nc j).2.1
    rw [same] at h f
    exact ⟨exactMap,g,h,f,le⟩
  have ok:=Motion.Foyer.transfer cp c ripe.1 u v b ripe.2.2
  apply α.more (α.both p.decoded ok)
  intro j e
  rw [e.1.2]
  exact ⟨e.2.1,e.2.2.1⟩

/-- A single comparison at the outer fixed integer r, applied only
after the grid and the active set have been chosen. -/
def Judgment (A H D d r:Nat) (line:Nat→Ridgeway V K)
    (a₀:Nat→Piece V) : Prop :=
  (∀j,(line j).hot (a₀ j) ∧ Native A H D d r (line j) (a₀ j)) →
    ∃α:Ultra,∀φ q,Still A α line a₀ φ q → Ripe α line φ q

def Promotion (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧
    ∀N₀:Nat,∃r:Nat,N₀≤r ∧ D<r ∧ ∃line:Nat→Ridgeway V K,
      (∀N,Parked π A H D d r N (line N)) ∧
      ∀b a,Judgment A H D d r (fun j=>line (b+j)) a

theorem Promotion.parade (cp:Supremum K) (v:Promotion π) : Parade π := by
  obtain ⟨A,H,D,d,a,b,c,f⟩:=v
  refine ⟨A,H,D,d,a,b,c,?_⟩
  intro N₀
  obtain ⟨r,u,h,line,g,j⟩:=f N₀
  refine ⟨r,u,by omega,(fun i=>(line i).sharp A H D d r),fun i=>(g i).sharp,?_⟩
  intro z t w
  have valid:∀i,Native A H D d r (line (z+i)) (t i):=fun i=>(w i).2
  obtain ⟨α,v⟩:=j z t w
  obtain ⟨φ,q,s⟩:=shutter cp α a h valid
  obtain ⟨n,o⟩:=Ultra.exists_at (s.realize cp valid (v φ q s))
  exact ⟨n,o⟩

def Promotes (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Promotion π

theorem opening_of_promotion (cp:Supremum K) (v:Promotes V K) : OpeningOne V K :=
  opening_of_parade (fun R D a b π p=>(v R D a b π p).parade cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.shutter
#print axioms Aperture101.Burst.Meter.Still.realize
#print axioms Aperture101.Burst.Meter.opening_of_promotion

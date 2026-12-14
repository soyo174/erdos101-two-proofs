import PaletteMoments101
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

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}

open Array101.Harp (dot dot_linear Scalar)
variable {bb:Quad V→Piece V} {deck:List (Quad V×Piece V)}
    {card:Quad V×Piece V→List (Quad V)}

/-- The new vertical coordinate, while only height-bounded on a small
tile, is defined as a genuine scalar column on the entire mother. -/
theorem Gauge.mother (q:Gauge s t x y Z R d₀ Y w)
    (p:Shines P x y Z) : Scalar P x Y := by
  obtain ⟨f,m,v⟩:=q.base
  obtain ⟨c,_,u⟩:=Aperture101.scale_down q.positive (show (0:K)<1 by grind)
  refine ⟨fun e=>c*((Z e).1-(Z f).1),fun e=>c*((Z e).2-(Z f).2),?_⟩
  intro e me j
  have a:attends e (name j e):=by cases j <;> simp [attends,name]
  have i:=p _ me _ a
  have r:=q.parents _ m (name j e)
  rw [i] at r
  unfold Radar.val at r
  rw [v] at r
  simp only at r
  grind only

/-- All tests needed for moving the same incidence flag between tiles.
Membership in a child is fixed by an already existing grid, not by
running a new partition adapted to the event. -/
structure Deck (s E:List V) (t P U B:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (h:Quad V→K) (δ:K) (A G N n k m M H₀ r:Nat) (event:Piece V→Prop)
    (bb:Quad V→Piece V) (deck:List (Quad V×Piece V))
    (card:Quad V×Piece V→List (Quad V)) : Prop where
  pack : Sample E P U B x y Z h δ A G N n k m M bb deck card
  tags : ∀l∈deck,event l.2 ∧ Active s E t P (card l) x y Z A H₀ k r l.2
  flat : ∀l∈deck,∀{a:K} {Y:V→K} {w:Quad V→K×K},
    Gauge l.2.1 l.2.2 x y Z (A:K) a Y w →
    Scalar P x Y ∧ ∀f∈card l,
      h l.1 ≤ 2*((A:K)+1)*a ∧
      ∀i∈support E (card l),Box (8*((A:K)+1)*((A:K)+1)*δ) (Y i-Radar.val w f (x i))

/-- Parent-sheet test against arbitrary existing joint-grid children.
Only the first star pruning is charged to the whole parent, independently
of the event and of the descendant's chosen normalization. -/
theorem Sisters.sieve (q:Sisters s t x y Z A H l labels marks)
    (iz:z₀∈l) (e:Quad V) (me:e∈marks z₀) (b:Nat) (pb:0<b)
    (locality:∀f∈marks z₀,Near b (post s t x y Z e) (post s t x y Z f))
    (G:Nat) (g:0<G) :
    let P:=marks z₀
    ∃E:List V,E.Sublist s ∧ E.length≤budget A H*b ∧ Listens s E P x y Z ∧
      Arena E P x y Z A G ∧
      ∃L:List (Quad V), L.Sublist P ∧ G*(P.length-L.length)≤4*(E.length*E.length) ∧
      ∀k:Nat,4<k→k≤E.length→∃h:Quad V→K,
      ∀{r k' H₀:Nat} {piles:Point→List (Piece V)},
      Districts s P (zone s t x y Z r) x y Z A H H₀ k' r piles →
      k≤r→k≤k'→∀event:Piece V→Prop,
      let c:=zone s t x y Z r
      let U:=stock L c piles event
      let M:=budget A H*r/(k'+1)
      (stock P c piles event).length ≤ U.length+(P.length-L.length) ∧
      ∀δ:K,radial A δ→∀N:Nat,0<N→(A:K)≤δ*(N:K)→
      ∃B:List (Quad V), Crown E P U B x y Z h A G N k δ ∧
        ∀n m:Nat,0<m→∃bb deck card,Deck s E t P U B x y Z h δ A G N n k m M H₀ r event bb deck card := by
  intro P
  have u:=q.true_chart
  have p:=q.sub _ iz
  have ar:Arena s t x y Z A H:=⟨u.gr,u.sh,u.gp,u.bx,q.positive,(q.good z₀ iz _ me).cost⟩
  obtain ⟨E,es,cap,hear,ar',th',L,lp,fee,o⟩ :=
    installation ar u.th (q.good z₀ iz) p me pb locality G g
  refine ⟨E,es,cap,hear,ar',L,lp,fee,?_⟩
  intro k pk le
  obtain ⟨h,w⟩:=o k pk le
  refine ⟨h,?_⟩
  intro r k' H₀ piles regions kr kk event c U M
  refine ⟨stock_loss lp event,?_⟩
  intro δ rd N pn gn
  have pr:0<r:=by omega
  have ul:U.Sublist L:=List.filter_sublist
  have up:=ul.trans lp
  obtain ⟨B,cr,dist⟩:=w U ul δ rd.1 rd.2.1 N pn gn
  refine ⟨B,cr,?_⟩
  intro n m mp
  obtain ⟨badge,valid⟩:=stockBadge L c piles event
  have z (f) (mx:f∈B) : ClosePair Z f f (2*(δ*h f)) := by
    have v:=OrderedRing.mul_pos rd.1 (cr.edge _ mx).2
    unfold ClosePair Box
    grind
  obtain ⟨deck,card,sm⟩:=sample (q:=fun e=>stamp s t x y (Z e)) (badge:=badge)
    ar' th' cr up rd.2.2 pr kr regions.limit
    (fun a b y j=>dist _ b _ (up.subset (cr.sub b)) _ (up.subset j) (z _ b))
    (fun _ m=>(valid _ m).1) n m
  have tag:=attach u hear p regions pr kk valid sm mp
  refine ⟨badge,deck,card,sm,tag,?_⟩
  intro l ml a Y w g
  exact ⟨g.mother ar'.shines,page_flat ar' rd cr sm ml (tag _ ml).2 g⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Gauge.mother
#print axioms Aperture101.Burst.Meter.Sisters.sieve
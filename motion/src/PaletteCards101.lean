import PaletteMild101
import PaletteMoments101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101
open Variation hiding dot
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
variable {G₁ G₂:V→Fin m→K} {β γ ζ ξ : K}

open Motion.Foyer (Shadow Pillars Thick Unwinds raw_chart rigid)
open Germ (Ultra)
variable {π:Motion.Beacon.Sample V K} {f:Nat→Ridgeway V K} {c₀:Nat→Piece V}
  {p₀:Nat→K} {YY:Nat→V→K} {WW:Nat→Quad V→K×K} {α:Ultra}

open Array101.Ripple (Soft)
open Germ (Follows bounded same_limit)
open Motion.Foyer (Reads Faint)
open Motion.Ridge.Hull (Chart Seen)
variable {XX:Nat→V→K} {Z₀:Nat→V→Fin m→K} {zz:Nat→V→K} {z₁:V→K}

open Motion.Ridge.Compression (Mode)
open Motion.Foyer (Flicker)
variable {seat:Nat→Quad V} {wave:Nat→Mode V K}
    {φ:Nat→Nat→V} {q₀:Mold K}

open Motion.Beacon (rename renamed)
open Motion.Ridge.Hull (move Size)
open Array101.Chime (depth)
variable {MM:Nat→Fin m→K} {η₁:K}



variable {Q P₀ M₀ b₀ i₀ v₀ : Nat} {value:Piece V→Nat}

variable {p : Point}

open Array101.Hol.Physical (Barrier Cages)
open Array101.Abel (NoCode)
open Motion.Foyer (independent pins_test soft_total)
variable {g₀ h₀:Nat}

variable {L₀ G₀:Nat}

variable {J₁ gross:Nat} {cuts₀:Piece V→Point→List (Piece V)} {take₀:Piece V→Piece V→Prop}

variable {w₀:Runway π A H Q H₀}

variable {Δ : Nat}

variable {β₀ η₀ ε₀:K} {c':Piece V}

open Meridian (tiny tiny_pos tiny_follows)
variable {Z₂:V→Fin (m+3)→K} {Z₃:Nat→V→Fin (m+3)→K} {cs:Nat→Piece V}

variable {ws:Nat→Runway π A H Q H₀} {tick₀:Nat→Piece V→Nat}
  {duty:K→Nat→Piece V→Piece V→Prop}

variable {J₀:Nat} {hot:Piece V→Prop}

open Array101
open Array101.Reed (Height low diff product linked lift_y tall gain crossLift room)
open Array101.Wave (Lift Normed z_link)
open Array101.Hol (yes total_plus total_mono count_total)
open Array101.Abel (selected)
open Meridian (role_distinct)
variable {U₁ V₁:V→K} {S₁:Quad V→K×K} {j₁:Role}

open Array101.Reed (altitude datum elevate)
variable {ss:Nat→List V} {tt:Nat→List (Quad V)}
  {YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}
variable {coord₁ coord₂ coord₃:Nat→V→K} {ρ₁ ρ₂ ρ₃:V→K} {r₁:Mode V K}

variable {dir:Nat→Quad V→V→Fin k→K} {dir₀:Quad V→V→Fin k→K}

variable {cards:List (List (Quad V))}

/-- Finite data offered to the two-sample limit. All normalizations (both
coordinates of W) belong to the original parent, not the cards.
The moments use the pooled counts, hence dominate any fixed role. -/
structure Cards (s:List V) (t:List (Quad V)) (x:V→K) (W:Quad V→K×K)
    (B m u:Nat) (ε:K) (cards:List (List (Quad V))) : Prop where
  clean : cards.flatten.Nodup
  sub : cards.flatten⊆t
  large : s.length*s.length≤B*cards.flatten.length
  sizes : ∀c∈cards,m≤c.length ∧ (support s c).length*(support s c).length≤B*c.length
  close : ∀c∈cards,∀e∈c,∀f∈c,Box ε ((W f).1-(W e).1) ∧ Box ε ((W f).2-(W e).2)
  angular : ∀i∈s,∀j∈s,1≤(u:K)*rad (x j-x i)→
    rad (x j-x i)*tot cards (fun c=>loading K c i j)≤(B:K)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Sample.regular (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page) :
    (D₀.map page).flatten.Nodup ∧ (D₀.map page).flatten⊆U := by
  rw [←List.flatMap_def]
  constructor
  · have key : ∀l:List (Quad V × I), l ⊆ D₀ → l.Nodup →
        (l.flatMap page).Nodup := by
      intro l
      induction l with
      | nil=>simp
      | cons i l ih=>
        intro inside nd
        obtain ⟨notmem,nodup⟩:=List.nodup_cons.mp nd
        have b:i∈D₀ := inside List.mem_cons_self
        have rest : l⊆D₀ := fun _ m=>inside (List.mem_cons_of_mem _ m)
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨(sm.geometry _ b).gr.nd,ih rest nodup,?_⟩
        intro e pe g pg eq
        obtain ⟨j,m,m'⟩:=List.mem_flatMap.mp pg
        subst g
        exact notmem ((sm.unique i b j (rest m) e pe m').symm ▸ m)
    exact key _ (fun _ m=>m) sm.clean
  intro e pe
  obtain ⟨l,m,m'⟩:=List.mem_flatMap.mp pe
  exact (sm.single _ m _ m').1

def costPair (A n M:Nat):Nat:=(1+2*A)*(strips A (flap A)*(9*M))*(n*n)

theorem Sample.release (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (ar:Arena E P x y Z A G) (up:U⊆P)
    (nd:S.Nodup) (se:S⊆E)
    (bill:S.length*S.length≤B₀*mass D₀ (fun l=>(page l).length))
    (nn:n*n≤B₀) (price:costPair A n M≤B₀)
    (near:∀l∈D₀,∀e∈page l,∀f∈page l,Box ε ((w f).1-(w e).1) ∧ Box ε ((w f).2-(w e).2))
    (pd:0<δ) (small:2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1) :
    Cards S P x w B₀ m u ε (D₀.map page) := by
  refine ⟨sm.regular.1,fun _ z=>up (sm.regular.2 z),?_,?_,?_,?_⟩
  · rwa [←List.flatMap_def,all_length]
  · intro c mc
    obtain ⟨l,b,rfl⟩:=List.mem_map.mp mc
    obtain ⟨g,t⟩:=sm.dense _ b
    have x:(support S (page l)).length≤(support E (page l)).length:=
      (cell nd).length_le_of_subset (fun _ z=>mem.mpr ⟨se (mem.mp z).1,(mem.mp z).2⟩)
    exact ⟨t,Nat.le_trans (Nat.mul_le_mul x x) (Nat.le_trans (Nat.le_of_lt g)
      (Nat.mul_le_mul_right _ nn))⟩
  · intro c mc
    obtain ⟨l,b,rfl⟩:=List.mem_map.mp mc
    exact near l b
  intro i a j b q
  have bound:=sm.second ar.box (se a) (se b) pd q small
  have c:=cast_le (K:=K) price
  simp only [costPair,Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_one] at c
  simp only [Semiring.natCast_mul] at bound
  rw [show ((2:Nat):K)=2 by grind only] at c
  simp only [tot,List.map_map,Function.comp_def]
  exact Std.le_trans bound c

/-- A single constant controls all the card tests. The card distribution
may depend on the tolerance, minimum size and angular resolution. -/
def Concentrates (α:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX:Nat→V→K) (WW:Nat→Quad V→K×K) (G:Nat→Quad V→V→Fin k→K) : Prop :=
  ∃B:Nat,0<B ∧ ∃γ:K,0<γ ∧
    ∀ε:K,0<ε→∀m u:Nat,0<m→0<u→α.p (fun n=>
      ∃cards,Cards (ss n) (tt n) (XX n) (WW n) B m u ε cards ∧
        ∀c∈cards,Oblique (XX n) c (G n) γ ε)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Cards.bounds (h:Cards s t x w B₀ m u ε cards)
    {c:List (Quad V)} (b:c∈cards) :
    c⊆t ∧ m≤c.length ∧ (support s c).length*(support s c).length≤B₀*c.length :=
  ⟨fun _ q=>h.sub (List.mem_flatten.mpr ⟨_,b,q⟩),h.sizes _ b⟩

theorem Cards.rare (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (B Q:Nat) (o:Role) :
    ∃m₀:Nat,0<m₀ ∧ ∃η:K,0<η ∧ ∀{s:List V} {t:List (Quad V)}
      {x y:V→K} {w:Quad V→K×K} {ε:K} {cards:List (List (Quad V))} {m u:Nat},
      m₀≤m→Raw s t x y w R→Cards s t x w B m u ε cards→
      ∀c∈cards,∀v:K,Q*count c (fun e=>Box η (x (name o e)-v))<c.length:=by
  obtain ⟨J,j,η,p,no⟩:=Motion.solo_rare law cg bar cp R B Q o
  refine ⟨J*J,Nat.mul_pos j j,η,p,?_⟩
  intro s t x y w ε cards m u cut raw h c b
  obtain ⟨sub,sz,den⟩:=h.bounds b
  have inc : ∀e∈c,∀i,attends e i→i∈support s c :=
    fun e a i z=>mem.mpr ⟨incident_mem raw.gr (sub a) z,e,a,z⟩
  have r:Raw (support s c) c x y w R:=by
    have nd:c.Nodup:=by
      obtain ⟨l,k,q⟩:=List.append_of_mem b
      have clean:=h.clean
      rw [q,List.flatten_append,List.flatten_cons,List.nodup_append,List.nodup_append] at clean
      exact clean.2.1.1
    have k:(support s c).Sublist s:=List.filter_sublist
    have gr:=raw.gr
    refine ⟨⟨⟨⟨fun _ a=>gr.g.points.nz _ (k.subset a),fun _ a _ z=>
      gr.g.points.distinct _ (k.subset a) _ (k.subset z)⟩,
      fun _ a=>gr.g.properE _ (sub a),fun _ a=>⟨inc _ a _ (.inl rfl),
      inc _ a _ (.inr (.inl rfl)),inc _ a _ (.inr (.inr (.inl rfl))),
      inc _ a _ (.inr (.inr (.inr rfl)))⟩⟩,fun _ z=>gr.col _ (sub z),k.nodup gr.nv,nd,
      fun _ z _ v=>gr.uq _ (sub z) _ (sub v),fun _ z _ v=>gr.apart _ (sub z) _ (sub v)⟩,?_,
      fun _ v=>raw.sh _ (sub v),fun _ v _ z=>raw.gp _ (sub v) _ (sub z),
      fun _ z=>raw.bx _ (k.subset z)⟩
    intro u p v q ne
    have a := raw.th _ (k.subset p) _ (k.subset q) ne
    unfold CapAD101.pop at *
    rw [Harvest.mtick] at a ⊢
    exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _ k)) a
  have bound:=(Hol.Physical.sides r.gr).2.2
  have big:J≤(support s c).length:=by
    rw [Nat.pow_two] at bound
    have l:=Nat.le_trans cut (Nat.le_trans sz bound)
    exact Nat.le_of_not_gt (fun z=>Nat.not_lt_of_ge l (Nat.mul_lt_mul_of_lt_of_lt z z))
  exact no big (by rwa [Nat.pow_two]) r

theorem load_first (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (c:List (Quad V)) (i j:V):
    ((count c fun e=>e.a=i):K)*((count c fun e=>e.a=j):K)*(c.length:K)⁻¹ ≤
      loading K c i j := by
  have f (z:V) : (count c fun e=>e.a=z)≤visits c z :=
    Hol.count_mono (p:=fun e=>e.a=z) (q:=fun e=>attends e z) c
      (fun _ _ h=>.inl h.symm)
  have b:=cast_le (K:=K) (Nat.mul_le_mul (f i) (f j))
  rw [Semiring.natCast_mul,Semiring.natCast_mul] at b
  by_cases h:c.length=0
  · simp only [loading,h,Semiring.natCast_zero,Field.inv_zero,Semiring.mul_zero]
    exact Std.le_refl _
  have pp:=cast_le (K:=K) (show 1≤c.length by omega)
  have cp:0<(c.length:K):=by grind only
  apply cancel cp
  unfold loading
  rw [Semiring.mul_assoc,Semiring.mul_assoc (_*_),Field.inv_mul_cancel (by grind only)]
  grind only

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Sample.regular
#print axioms Aperture101.Burst.Meter.Sample.release
#print axioms Aperture101.Burst.Meter.Cards.bounds
#print axioms Aperture101.Burst.Meter.Cards.rare
#print axioms Aperture101.Burst.Meter.load_first
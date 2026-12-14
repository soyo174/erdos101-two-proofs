import PaletteGround101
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


variable {p:Ridgeway V K} {b:Piece V} {Z₂:V→Fin (m+3)→K}

open Meridian (tiny tiny_pos tiny_follows)
variable {Z₃:Nat→V→Fin (m+3)→K} {hot:Nat→Piece V→Prop} {child:Nat→Piece V}
    {δs:Nat→K} {id₁:Nat→Nat}

variable {tests:Nat→Trial V K A (m+3) β η}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K}
    {idx:Nat→Nat}

/-- After choosing the outer ultrafilter it suffices to have a
single inner-large experiment at each fixed finite size. It can
carry all the companion pieces of the same cell. -/
def Prepared (π:Motion.Beacon.Sample V K) (α:Ultra)
    (tests:Nat→Trial V K A (m+3) β η) : Prop :=
  ∃P:Nat→Nat→Prop, (∀n,(tests n).inside.p (P n)) ∧
    ∀j:Nat→Nat,(∀n,P n (j n))→
      Ground π A m α (fun n=>(tests n).line (j n)) (fun n=>(tests n).piece (j n))
        (fun n=>(tests n).Z (j n))

theorem Prepared.pays (cp:Supremum K)
    (d:Prepared π α tests) (sel:Selected tests α idx X₁ Y₁ W₁)
    (opt:Optimal tests α X₁ Y₁ W₁) (a:0<A) (b:0<β) (v:0<η) :
    Pasture π := by
  obtain ⟨t,p,k⟩:=Aperture101.scale_down (show (0:K)<3 by grind) v
  obtain ⟨P,ev,all⟩:=d
  obtain ⟨j,h,u⟩:=sel.realize cp b p (by grind only) opt P ev _ (tiny_pos K)
  exact (all j h).pasture cp a b u

def Foundry (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A m:Nat,∃β η:K,0<A ∧ 0<β ∧ 0<η ∧
    ∃tests:Nat→Trial V K A (m+3) β η,∃α:Ultra,
    ∃idx X₁ Y₁ W₁,Selected tests α idx X₁ Y₁ W₁ ∧
      Optimal tests α X₁ Y₁ W₁ ∧ Prepared π α tests

def Foundries (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Foundry π

theorem Foundry.pays (cp:Supremum K) (v:Foundry π) : Pasture π := by
  obtain ⟨_,_,_,_,a,b,c,_,_,_,_,_,_,sel,opt,d⟩:=v
  exact d.pays cp sel opt a b c

theorem opening_of_foundries (cp:Supremum K) (v:Foundries V K) : OpeningOne V K :=
  opening_of_pastures cp (fun R D a b π p=>(v R D a b π p).pays cp)

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Prepared.pays
#print axioms Aperture101.Burst.Meter.Foundry.pays
#print axioms Aperture101.Burst.Meter.opening_of_foundries

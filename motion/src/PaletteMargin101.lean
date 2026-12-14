import PaletteTrial101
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

theorem Checkpoint.slacken (test:Checkpoint s G₁ η)
    (close:∀i∈s,∀j,Box ε (G₂ i j-G₁ i j))
    (a:0<η₁) (b:0≤ε) (le:η₁+(m:K)*ε<η) : Checkpoint s G₂ η₁ := by
  have hn:=cast_le (K:=K) (Nat.zero_le m)
  rw [Semiring.natCast_zero] at hn
  have l:=OrderedRing.mul_nonneg hn b
  have c:0<η₁+(m:K)*ε:=by grind only
  have d:0<η:=by grind only
  obtain ⟨C,hc,id⟩:=Aperture101.scale_down d (show (0:K)<1 by grind)
  apply Classical.byContradiction
  intro bad
  obtain ⟨q,small,bnd,j,e⟩:=Checkpoint.failed bad
  have t:=test.inverse d id c q (by
    intro i hi
    have shift:=dot_small (close _ hi) bnd
    have symm (v w:Fin m→K) : dot v w=dot w v := by
      unfold dot
      exact congrArg _ (show (fun i=>v i*w i)=(fun i=>w i*v i) by funext z;grind only)
    have g:=dot_linear q (G₂ i) (G₁ i) (0-1)
    rw [symm,show (fun j=>G₂ i j-G₁ i j)=(fun j=>G₂ i j+(0-1)*G₁ i j) by
      funext j;grind only] at shift
    rw [g,symm q (G₂ i),symm q (G₁ i)] at shift
    have v:=small i hi
    unfold Box at v shift ⊢
    grind only) j
  rw [←rad_box,e] at t
  have x:=OrderedRing.mul_lt_mul_of_pos_left le hc
  grind only

/-- Forgetting the three gauge coordinates commutes with the order
used for the parent's soft frame. -/
def extras (Z₂:V→Fin (m+3)→K) (i:V) (j:Fin m):K:=Z₂ i j.succ.succ.succ

theorem close_base {J₁ J₂:V→Fin (m+3)→K}
    (small:∀i∈s,∀j,Box ε (J₂ i j-J₁ i j)) (hp:0≤ε) :
    ∀i∈s,∀j,Box ε (facade x y (extras J₂) i j-facade x y (extras J₁) i j) := by
  intro i h
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  exact ⟨by unfold Box;grind only,by unfold Box;grind only,by unfold Box;grind only,
    fun _=>small _ h _⟩

def Reserved (m:Nat) (G:V→Fin (m+3)→K) (y:V→K) (x:V→K)
    (s:List V) (γ:K) : Prop :=
  Checkpoint s (facade x y (extras G)) γ

/-- Move the returned *extra* true columns to a much smaller child.
No comparison of parent and child diameters is used. -/
theorem Rebuilt.reserve
    (u:Rebuilt p b (m+3) Z₂ β η ε)
    (shine:Shines b.2 p.x p.y p.Z)
    (member:C.1⊆b.1)
    (g:Gauge C.1 C.2 p.x p.y p.Z (A:K) d₀ Y w)
    (ord:Reserved m Z₂ Y p.x C.1 γ)
    (a:0<η₁) (b₀:0≤ε) (le:η₁+((m+3:Nat):K)*ε<γ)
    (h₁:(A:K)+1≤ζ) (h₂:2*β≤ζ) (e:Piece V→Prop) :
    Budget (m+3) ζ η₁ ⟨b.1,b.2,p.x,p.y,p.Z,e⟩ C := by
  obtain ⟨_,eq,G,bnd,close⟩:=u
  have sh:=g.mother shine
  refine ⟨Nat.le_of_eq eq,facade p.x Y (extras G),
    facade_scalars sh (fun _=>bnd.scalar _),?_,?_⟩
  · exact facade_bound g h₁ (fun _ h _=>(bnd.size _ (member h) _).widen h₂)
  exact Checkpoint.slacken ord
    (close_base (fun i h=>close i (member h)) b₀) a b₀ le

/-- A child's norm test against a fixed basis is the same test after
normalizing the height, even if the slope was extremely compressed in
the original chart. -/
theorem reserve_scalar (u:Dried s t x Z₂ β η) (shine:Shines t x y Z)
    (member:C.1⊆s) (g:Gauge C.1 C.2 x y Z (A:K) d₀ Y w)
    (good:Reserved m Z₂ Y x C.1 γ)
    (h₁:(A:K)+1≤ζ) (h₂:β≤ζ) :
    Dried C.1 t x (facade x Y (extras Z₂)) ζ γ :=
  ⟨facade_scalars (g.mother shine) (fun _=>u.scalar _),
   facade_bound g h₁ (fun _ h _=>(u.size _ (member h) _).widen h₂),good⟩

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Checkpoint.slacken
#print axioms Aperture101.Burst.Meter.close_base
#print axioms Aperture101.Burst.Meter.Rebuilt.reserve
#print axioms Aperture101.Burst.Meter.reserve_scalar

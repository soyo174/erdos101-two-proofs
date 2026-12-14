import PaletteReach101
import ApertureFoyerFacade101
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

/-- Direction features of a label, omitting its physical height. -/
def spoke (x:V→K) (Z₁:V→Fin m→K) (i:V):Fin (m+2)→K :=
  leadIn 1 (leadIn (x i) (Z₁ i))

theorem faint_spoke
    (u:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (f:∀j,Faint α ss tt XX (fun n i=>Z₀ n i j)) (a:Fin (m+2)→K) :
    Faint α ss tt XX (fun n i=>dot (spoke (XX n) (Z₀ n) i) a) := by
  apply faint_dot
  have w:=Motion.Foyer.faint_facade u f
  simp only [facade,trio,spoke,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ] at w ⊢
  exact ⟨w.1,w.2.1,f⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Faint.replace
    (u:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (v:Faint α ss tt XX coord₁)
    (e:α.p (fun n=>∀i∈ss n,coord₂ n i=coord₁ n i)) : Faint α ss tt XX coord₂ := by
  obtain ⟨⟨b,l,bnd⟩,h⟩:=v
  refine ⟨⟨b,l,α.more (α.both e bnd) (fun n k i p=>by rw [k.1 _ p];exact k.2 i p)⟩,?_⟩
  intro ε ep
  apply α.more (α.both e (α.both u (h _ ep)))
  rintro n ⟨v,q,S,x⟩
  refine ⟨S,?_⟩
  intro e z j
  rw [v _ ((Motion.Foyer.raw_chart q.raw).1 e z j)]
  exact x e z j

theorem faint_feature
    (u:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (f:∀j,Faint α ss tt XX (fun n i=>Z₀ n i j)) (a:Fin (m+2)→K)
    (e:α.p (fun n=>∀i∈ss n,zz n i=dot (spoke (XX n) (Z₀ n) i) a)) : Faint α ss tt XX zz :=
  Faint.replace u (faint_spoke u f a) e

/-- The data are taken on one sheet. The original ambient grid is
not recomputed in this normalized gauge. -/
structure Band (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V)
    (p:Nat→K) (Y:Nat→V→K) (W:Nat→Quad V→K×K)
    (Z:Nat→V→Fin m→K) (η:K) : Prop where
  quota : 0<Q
  strong : 0<H₀
  grows : Growing α ws
  member : ∀n,c n∈(ws n).F
  gauge : α.p (fun n=>Gauge (c n).1 (c n).2 (ws n).x (ws n).y (ws n).Z
    (A:K) (p n) (Y n) (W n))
  extras : ∀j,Faint α (fun n=>(c n).1) (fun n=>(c n).2)
    (fun n=>(ws n).x) (fun n i=>Z n i j)
  pos : 0<η
  check : α.p (fun n=>Checkpoint (c n).1 (facade (ws n).x (Y n) (Z n)) η)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Growing.size (h:Growing α ws) (b:∀n,c₀ n∈(ws n).F) (N:Nat):
    α.p (fun n=>N≤(c₀ n).1.length) := by
  apply α.more (h (Q*N+1))
  intro n l
  have w:=((ws n).paid.width _ (b n)).2.2.2
  exact Nat.le_of_not_gt (fun z=>by
    have a:=Nat.mul_le_mul_left Q (Nat.le_of_lt z)
    omega)

theorem Band.cast (_u:Band α ws c₀ p₀ YY WW Z₀ η) : 1≤(A:K) := by
  have h:1≤A:=(ws 0).paid.sisters.positive
  simpa only [Semiring.natCast_one] using (cast_le (K:=K) h)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Band.force (u:Band α ws c₀ p₀ YY WW Z₀ η) :
    α.p (fun n=>Strong (c₀ n).1 (c₀ n).2 H₀) :=
  α.all (fun n=>((ws n).paid.width _ (u.member n)).2.1)

theorem Band.faint (u:Band α ws c₀ p₀ YY WW Z₀ η) (a:Fin (m+2)→K)
    (e:α.p (fun n=>∀i∈(c₀ n).1,zz n i=dot (spoke (ws n).x (Z₀ n) i) a)) :
    Faint α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) zz :=
  faint_feature u.gauge u.extras a e

theorem Band.remote (u:Band α ws c₀ p₀ YY WW Z₀ η)
    (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (no:¬ Unwinds α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) YY WW) :
    ∃wave,Flicker α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) WW wave ∧
      Remote α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) YY wave :=
  remote_motion law cg bar cp u.cast u.strong u.gauge u.force (u.grows.size u.member) no

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.faint_spoke
#print axioms Aperture101.Burst.Meter.faint_feature
#print axioms Aperture101.Burst.Meter.Growing.size
#print axioms Aperture101.Burst.Meter.Band.faint
#print axioms Aperture101.Burst.Meter.Band.remote
import PaletteSpokes101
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

/-- Test on a child: all extra directions are evaluated at ONE
marked row. The height, in contrast, is the child's own true height. -/
def Pass (w:Runway π A H Q H₀) (G:Quad V→V→Fin k→K) (γ:K) (b:Piece V) : Prop :=
  ∃e∈b.2,∃p:K,∃Y W,Gauge b.1 b.2 w.x w.y w.Z (A:K) p Y W ∧
    Checkpoint b.1 (facade w.x Y (G e)) γ

def Holds (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V)
    (G:Nat→Quad V→V→Fin k→K) : Prop :=
  ∀d J:Nat,0<d→0<J→∃γ:K,0<γ ∧ ∃N:Nat,∀r:Nat,N≤r→
    α.p (fun n=>Loss (ws n) d r J (c n) (Pass (ws n) (G n) γ))

def combined (W:Nat→Quad V→K×K) (Z:Nat→V→Fin m→K)
    (wave:Nat→Mode V K) (n:Nat) (e:Quad V) (i:V) : Fin (m+1)→K :=
  leadIn (anchored (W n) e (wave n) i) (Z n i)

/-- Two sources of features: inherited columns, or inherited
columns plus the normal component of a nontrivial motion. -/
inductive Beam (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V) :
    {k:Nat} → (Nat→Quad V→V→Fin k→K) → Prop where
  | plain {m:Nat} {p Y W} {Z:Nat→V→Fin m→K} {η:K}
      (u:Band α ws c p Y W Z η) : Beam α ws c (fun n _=>Z n)
  | active {m:Nat} {p Y W} {Z:Nat→V→Fin m→K} {η:K} {w:Nat→Mode V K}
      (u:Band α ws c p Y W Z η)
      (f:Flicker α (fun n=>(c n).1) (fun n=>(c n).2) (fun n=>(ws n).x) W w)
      (v:Remote α (fun n=>(c n).1) (fun n=>(c n).2) (fun n=>(ws n).x) Y w) :
      Beam α ws c (combined W Z w)

def Adherence (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ k:Nat} {α:Ultra}
    {ws:Nat→Runway π A H Q H₀} {c:Nat→Piece V} {G:Nat→Quad V→V→Fin k→K},
    Beam α ws c G→Holds α ws c G

theorem chosen_often (p:Nat→I→Prop) (d:I)
    (h:α.p (fun n=>∃i,p n i)) : ∃f:Nat→I,α.p (fun n=>p n (f n)) := by
  refine ⟨fun n=>if u:∃i,p n i then choose u else d,?_⟩
  apply α.more h
  intro n u
  simpa only [dif_pos u] using choose_spec u

theorem Design.band (h:Design α ws c₀ Z₃ β η) (qp:0<Q) (hp:0<H₀)
    (bp:0<β) (ep:0<η) (g:Growing α ws) (m₁:∀n,c₀ n∈(ws n).F) :
    ∃p Y W,Band α ws c₀ p Y W (fun n=>extras (Z₃ n)) η := by
  let q (n:Nat) (a:K×(V→K)×(Quad V→K×K)) :=
    Gauge (c₀ n).1 (c₀ n).2 (ws n).x (ws n).y (ws n).Z (A:K) a.1 a.2.1 a.2.2 ∧
    Z₃ n = facade (ws n).x a.2.1 (extras (Z₃ n))
  have u:=h 1 (by grind only)
  have v:α.p (fun n=>∃z,q n z):= by
    apply α.more u
    intro n t
    obtain ⟨d,Y,W,h⟩:=t.built
    exact ⟨(d,Y,W),h⟩
  obtain ⟨f,a⟩:=chosen_often q (0,(fun _=>0),(fun _=>(0,0))) v
  refine ⟨fun n=>(f n).1,fun n=>(f n).2.1,fun n=>(f n).2.2,
    qp,hp,g,m₁,α.more a (fun _ z=>z.1),?_,ep,?_⟩
  · intro j
    exact ⟨⟨β,Std.le_of_lt bp,α.more u (fun _ z _ i=>z.small _ i j.succ.succ.succ)⟩,
      fun ε p=>α.more (h ε p) (fun _ z=>z.column j.succ.succ.succ)⟩
  apply α.more (α.both a u)
  rintro n ⟨⟨_,r⟩,t⟩
  rw [←r]
  exact t.test

theorem Adherence.carries (p:Adherence V K) : Carries V K := by
  intro π A H Q H₀ m β η α ws c Z qp hp bp ep g mb v d J dp jp
  obtain ⟨_,_,_,u⟩:=v.band qp hp bp ep g mb
  obtain ⟨γ,b,N,h⟩:=p (.plain u) d J dp jp
  refine ⟨γ,b,N,fun r l=>α.more (h r l) ?_⟩
  intro n z
  apply z.improve
  rintro b ⟨_,_,w⟩
  exact w

def Crowds (w:Runway π A H Q H₀) (r:Nat) (a:Piece V) : Prop :=
  ∀e∈a.2,∀f∈a.2,Near r (post w.s w.t w.x w.y w.Z e) (post w.s w.t w.x w.y w.Z f)

theorem Band.close (u:Band α ws c₀ p₀ YY WW Z₀ η) (cp:Supremum K)
    (r:Nat) (ep:0<ε) :
    α.p (fun n=>∀e∈(c₀ n).2,∀f∈(c₀ n).2,
      Near r (post (ws n).s (ws n).t (ws n).x (ws n).y (ws n).Z e)
        (post (ws n).s (ws n).t (ws n).x (ws n).y (ws n).Z f)→
      Box ε ((WW n f).1-(WW n e).1) ∧ Box ε ((WW n f).2-(WW n e).2)) := by
  obtain ⟨a,p,one⟩:=Aperture101.scale_down ep (show (0:K)<1 by grind)
  obtain ⟨N,k⟩:=Sundial.arch cp a
  have n:0<N:=by
    cases N with
    | zero=>rw [Semiring.natCast_zero] at k;grind only
    | succ n=>omega
  have np:0<(N:K):=by grind only
  have w:=OrderedRing.mul_lt_mul_of_pos_right k ep
  have push (z:K) (l:Box 1 ((N:K)*z)):Box ε z:=by
    unfold Box at l ⊢
    exact ⟨cancel np (by grind only),cancel np (by grind only)⟩
  apply α.more (α.both u.gauge (u.grows.size u.member (curtain A H (pulse A N) r+1)))
  rintro j ⟨g,l⟩ e me f mf near
  have y:=(ws j).paid.sisters
  have s:=y.true_chart
  have good:=y.good (c₀ j) (u.member j)
  have ar:Arena (ws j).s (ws j).t (ws j).x (ws j).y (ws j).Z A H:=
    ⟨s.gr,s.sh,s.gp,s.bx,y.positive,(good e me).cost⟩
  have z:=(ws j).paid.width _ (u.member j)
  have v:(c₀ j).1⊆support (ws j).s (c₀ j).2:=
    fun i h=>mem.mpr ⟨z.1 h,z.2.2.1 _ h⟩
  have b:=(y.raw _ (u.member j)).gr.nv.length_le_of_subset v
  have h:=Gauge.contracts ar s.th good g (Nat.lt_of_succ_le (Nat.le_trans l b)) n me mf near
  exact ⟨push _ h.1,push _ h.2⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Loss.cell {alt:Piece V→Prop} (p:C∈w₀.F) (pr:0<r)
    (h:Loss w₀ d r J₀ C hot)
    (u:∀b:Piece V,b.1⊆C.1→b.2.Sublist C.2→Crowds w₀ r b→hot b→alt b) :
    Loss w₀ d r J₀ C alt := by
  intro piles y
  apply Nat.le_trans _ (h piles y)
  apply Nat.mul_le_mul_left
  apply part_shrink
  intro e me
  obtain ⟨b,x,q,t⟩:=me
  have g:=y.cut (zone w₀.s w₀.t w₀.x w₀.y w₀.Z r e)
  have m:=(g.guests b x).2
  have l:b.2.Sublist C.2:=m.trans List.filter_sublist
  refine ⟨b,x,q,fun z=>t (u b ?_ l ?_ z)⟩
  · intro i n
    obtain ⟨_,z,j⟩:=(g.active b x).2 i n
    exact incident_mem (w₀.paid.sisters.raw _ p).gr (l.subset z) j
  intro f mf j mj
  exact slot_diameter r pr ((mem.mp (m.subset mf)).2.trans (mem.mp (m.subset mj)).2.symm)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.chosen_often
#print axioms Aperture101.Burst.Meter.Design.band
#print axioms Aperture101.Burst.Meter.Adherence.carries
#print axioms Aperture101.Burst.Meter.Band.close
#print axioms Aperture101.Burst.Meter.Loss.cell
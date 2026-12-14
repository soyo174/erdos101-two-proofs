import PaletteRestore101
import ApertureFoyerRaw101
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

variable {tests:Nat→Trial V K A m β η}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K}
    {idx:Nat→Nat}
open Motion.Foyer (rigid_eq)

/-- The selected actual sequence provides a simultaneous shadow.
Neither the labels' number nor the original tables' scales are fixed. -/
theorem Selected.shadow (sel:Selected tests α idx X₁ Y₁ W₁) :
    Shadow α (fun n=>(tests n).q.s) (fun n=>(tests n).q.t)
    (fun n=>(tests n).q.X) (fun n=>(tests n).q.Y) X₁ Y₁
    (fun n=>(tests n).q.W) W₁ ((A:K)+1) := by
  have hn:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at hn
  exact ⟨by grind only,α.all (fun n=>(tests n).still.chart),
    α.all (fun n=>(tests n).still.caps.1),α.all (fun n=>(tests n).still.caps.2),
    fun _ ep=>α.more (sel _ ep) (fun _ m=>m.2.2)⟩

def Optimal (tests:Nat→Trial V K A m β η) (α:Ultra)
    (X₁ Y₁:Nat→Nat→K) (W₁:Nat→Quad Nat→K×K) : Prop :=
  let ss:=fun n=>(tests n).q.s
  let tt:=fun n=>(tests n).q.t
  ¬Thick α ss tt X₁ (m+1) ∧ Unwinds α ss tt X₁ Y₁ W₁

/-- This statement is on the original tables, after undoing the
roster change and height normalization, not on limiting charts. -/
def Trial.wins (g:Trial V K A m β η) (ρ:K) : Prop :=
  ∀ε:K,0<ε→g.inside.p
    (fun n=>Rebuilt (g.line n) (g.piece n) m (g.Z n) β ρ ε)

theorem Selected.wins (cp:Supremum K) (sel:Selected tests α idx X₁ Y₁ W₁)
    (p:0<β) (b:0<η₁) (lt:η₁+η₁<η)
    (q:Optimal tests α X₁ Y₁ W₁) :
    α.p (fun i=>(tests i).wins η₁) := by
  let a:=η₁+η₁
  have all (i:Nat):∃M:Nat→Fin m→K,
      Dried (tests i).q.s (tests i).q.t (tests i).q.X M β a := by
    obtain ⟨M,d,_⟩:=(tests i).still.dried cp (tests i).columns lt
    exact ⟨M,d⟩
  have u:Pillars α (fun n=>(tests n).q.s) (fun n=>(tests n).q.t)
      (fun n=>(tests n).q.X) (fun i=>choose (all i)) β a :=
    ⟨by unfold a;grind only,p,
      α.all (fun i=>(choose_spec (all i)).scalar),
      α.all (fun i=>(choose_spec (all i)).size),
      α.all (fun i=>(choose_spec (all i)).test)⟩
  apply α.more (rigid_eq cp sel.shadow u q.1 q.2)
  intro i z ε ep
  exact (tests i).still.refresh cp p (tests i).columns z.1 z.2 lt ep

/-- At an arbitrary set of inner-large constraints, the returned
basis can be realized on actual occurrences with any requested
positive errors, chosen separately after both sequences. -/
theorem Selected.realize (cp:Supremum K) (sel:Selected tests α idx X₁ Y₁ W₁)
    (p:0<β) (b:0<η₁) (lt:η₁+η₁<η) (q:Optimal tests α X₁ Y₁ W₁)
    (P:Nat→Nat→Prop) (mark:∀i,(tests i).inside.p (P i))
    (eps:Nat→K) (a:∀i,0<eps i) :
    ∃j:Nat→Nat, (∀i,P i (j i)) ∧ α.p (fun i=>
      let t:=tests i
      Rebuilt (t.line (j i)) (t.piece (j i)) m (t.Z (j i)) β η₁ (eps i)) := by
  have one (i:Nat):∃k,P i k ∧ ((tests i).wins η₁→
      Rebuilt ((tests i).line k) ((tests i).piece k) m ((tests i).Z k) β η₁ (eps i)):=by
    by_cases w:(tests i).wins η₁
    · obtain ⟨k,u,r⟩:=Ultra.exists_at ((tests i).inside.both (mark i) (w _ (a i)))
      exact ⟨k,u,fun _=>r⟩
    obtain ⟨k,u⟩:=Ultra.exists_at (mark i)
    exact ⟨k,u,fun h=>(w h).elim⟩
  exact ⟨fun i=>choose (one i),fun i=>(choose_spec (one i)).1,
    α.more (sel.wins cp p b lt q) (fun i=>(choose_spec (one i)).2)⟩


theorem Selected.charts (sel:Selected tests α idx X₁ Y₁ W₁) :
    α.p (fun n=>let g:=tests n
      FixedAt g.q.s g.q.t (g.map (idx n)) (g.piece (idx n)) ∧
      Raw g.q.s g.q.t (X₁ n) (Y₁ n) (W₁ n) (A:K)) := by
  apply α.more (sel 1 (by grind only))
  rintro n ⟨u,⟨d,Y,w,q,b,c,e⟩,_⟩
  refine ⟨u,?_⟩
  rw [b,c,e]
  rw [u.2] at q
  exact Motion.Foyer.raw u.1 (tests n).still.chart.1 q.raw

open Motion.Foyer (Accurate)

private theorem card_image {p:V→Prop} {q:I→Prop}
    (ρ:V→I) (h:∀i∈s,q (ρ i) ↔ p i) :
    count (s.map ρ) q=count s p := by
  induction s with
  | nil=>rfl
  | cons a l ih=>
    have v:=ih (fun i m=>h i (List.mem_cons_of_mem _ m))
    have k:=h _ List.mem_cons_self
    unfold count at v ⊢
    simp only [List.map_cons,List.filter_cons,k]
    split <;> simp [v]

theorem strong_image {ρ:V→I} (a:Accurate s ρ) (j:Seen s t)
    (p:Strong (s.map ρ) (t.map (rename ρ)) d) : Strong s t d := by
  intro test
  let q:=fun v:I=>∃i∈s,ρ i=v ∧ test i
  have u:∀i∈s,q (ρ i) ↔ test i:=by
    intro i m
    constructor
    · rintro ⟨x,k,e,h⟩
      exact a x k i m e ▸ h
    exact fun z=>⟨i,m,rfl,z⟩
  have v:∀e∈t,link q (rename ρ e) ↔ link test e:=by
    intro e m
    simp only [link,renamed,fun i=>u _ (j _ m i)]
  have b:=p q
  rw [card_image ρ u,card_image (p:=fun z=>¬test z) (q:=fun z=>¬q z)
    ρ (fun i m=>not_congr (u i m)),card_image (rename ρ) v] at b
  exact b

theorem Selected.strong (sel:Selected tests α idx X₁ Y₁ W₁)
    (p:α.p (fun n=>let c:=(tests n).piece (idx n);Strong c.1 c.2 d)) :
    α.p (fun n=>Strong (tests n).q.s (tests n).q.t d ∧
      Raw (tests n).q.s (tests n).q.t (X₁ n) (Y₁ n) (W₁ n) (A:K)) := by
  apply α.more (α.both p sel.charts)
  rintro n ⟨u,⟨inj,k⟩,chart⟩
  refine ⟨strong_image inj (tests n).still.chart.1 ?_,chart⟩
  dsimp only at u
  rw [k] at u
  exact u

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Selected.shadow
#print axioms Aperture101.Burst.Meter.Selected.wins
#print axioms Aperture101.Burst.Meter.Selected.realize
#print axioms Aperture101.Burst.Meter.Selected.charts
#print axioms Aperture101.Burst.Meter.strong_image
#print axioms Aperture101.Burst.Meter.Selected.strong

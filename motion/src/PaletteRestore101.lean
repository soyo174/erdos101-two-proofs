import PaletteCarry101
import ApertureFoyerReturnKey101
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

open Motion.Foyer (Accurate Offset)
open Motion.Ridge.Hull (Seen)

theorem Still.caps (st:Still A α f c₀ φ q₀) :
    (∀i∈q₀.s,Box ((A:K)+1) (q₀.X i) ∧ Box ((A:K)+1) (q₀.Y i)) ∧
    ∀e∈q₀.t,Box 1 (q₀.W e).1 := by
  obtain ⟨d,Y,w,p,x,y,u,_⟩:=st.photo
  constructor
  · intro i h
    exact ⟨(inherit_box (x i h) (α.more p.genuine (fun _ m=>m.raw.bx _
      (List.mem_map_of_mem h)))).widen (by grind only),
      inherit_box (y i h) (α.more p.genuine (fun _ m=>m.height _ (List.mem_map_of_mem h)))⟩
  intro e h
  exact inherit_box (u e h) (α.more p.genuine (fun _ m=>(m.bounded _ (List.mem_map_of_mem h)).1))

/-- True readings with the same finite rosters. Accuracy concerns
labels, not distinctness of geometric points in the frozen chart. -/
def Analogue (A:Nat) (q:Mold K) (p:Ridgeway V K) (b:Piece V)
    (ρ:Nat→V) (X Y:Nat→K) (W:Quad Nat→K×K) (δ:K) : Prop :=
  FixedAt q.s q.t ρ b ∧
  (∃d:K,∃Y₁:V→K,∃W₁:Quad V→K×K,
    Gauge b.1 b.2 p.x p.y p.Z (A:K) d Y₁ W₁ ∧
    X=p.x ∘ ρ ∧ Y=Y₁ ∘ ρ ∧ W=W₁ ∘ rename ρ) ∧
  Offset q.s q.t q.X q.Y X Y q.W W δ

theorem Still.probe (st:Still A α f c₀ φ q₀) (u:0<δ) :
    α.p (fun n=>∃X Y W,Analogue A q₀ (f n) (c₀ n) (φ n) X Y W δ) := by
  obtain ⟨d,Y,w,p,x,y,s,_⟩:=st.photo
  have z:=α.every q₀.s (fun n i=>Box δ ((f n).x (φ n i)-q₀.X i) ∧ Box δ (Y n (φ n i)-q₀.Y i))
    (fun i h=>α.both (x _ h _ u) (y _ h _ u))
  have t:=α.every q₀.t (fun n i=>Box δ ((w n (rename (φ n) i)).1-(q₀.W i).1))
    (fun i h=>s _ h _ u)
  apply α.more (α.both p.decoded (α.both z t))
  rintro n ⟨g,b,c⟩
  refine ⟨_,_,_,g,⟨_,_,_,p.normalized n,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i h
    have m:=b i h
    simp only [Function.comp_apply]
    unfold Box at m ⊢
    grind only
  intro e h
  have m:=c e h
  simp only [Function.comp_apply]
  unfold Box at m ⊢
  grind only

/-- A real full piece with the prescribed column error. The parent
table may have unrelated additional rows; the columns sought here are
columns on the piece, not extensions to the ambient table. -/
def Rebuilt (p:Ridgeway V K) (b:Piece V) (m:Nat) (Z₀:V→Fin m→K) (β γ ε:K) : Prop :=
  Full b.2 p.x p.y p.Z ∧ Array101.Chime.depth b.1 b.2 p.x=m ∧
  ∃G:V→Fin m→K, Dried b.1 b.2 p.x G (2*β) γ ∧
    ∀i∈b.1,∀j,Box ε (G i j-Z₀ i j)

theorem Still.rebuild (cp:Supremum K) (st:Still A α f c₀ φ q₀)
    (b:0<β) (u:Dried q₀.s q₀.t q₀.X MM β η)
    (v:∀i∈q₀.s,∀j,Follows α (fun n=>Z₀ n (φ n i) j) (MM i j))
    (g:Full q₀.t q₀.X q₀.Y q₀.W) (eq:Array101.Chime.depth q₀.s q₀.t q₀.X=m)
    (h:η₁+η₁=η) (a:0<ε) :
    α.p (fun n=>Rebuilt (f n) (c₀ n) m (Z₀ n) β η₁ ε) := by
  obtain ⟨ξ,k,p⟩:=Aperture101.scale_down (show (0:K)<2 by grind) a
  obtain ⟨δ,t,step⟩:=Motion.Foyer.return_key cp st.chart g u.scalar u.size u.test b h k
  obtain ⟨d,Y,w,r,x,y,_⟩:=st.photo
  have z:=α.every q₀.s (fun n i=>Box δ ((f n).x (φ n i)-q₀.X i) ∧ Box δ (Y n (φ n i)-q₀.Y i))
    (fun i u=>α.both (x _ u _ t) (y _ u _ t))
  have l:=α.every q₀.s
    (fun n i=>∀j∈List.finRange m,Box ξ (Z₀ n (φ n i) j-MM i j))
    (fun i hi=>α.every _ (fun n j=>Box ξ (Z₀ n (φ n i) j-MM i j))
       (fun j _=>v i hi j _ k))
  apply α.more (α.both r.decoded (α.both r.genuine (α.both z l)))
  rintro n ⟨⟨acc,hb⟩,u,v,bnd⟩
  obtain ⟨o,f,G,t₁,t₂,t₃,spec⟩:=step acc u v
  rw [hb]
  refine ⟨o,f.trans eq,G,⟨t₁,t₂,t₃⟩,?_⟩
  intro i hi j
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp hi
  have j₁:=spec i mi j
  have j₂:=bnd i mi j (List.mem_finRange j)
  unfold Box at j₁ j₂ ⊢
  grind only

theorem Still.refresh (cp:Supremum K) (st:Still A α f c₀ φ q₀)
    (b:0<β) (u:Damp α c₀ (fun n=>(f n).x) Z₀ β η)
    (g:Full q₀.t q₀.X q₀.Y q₀.W) (eq:Array101.Chime.depth q₀.s q₀.t q₀.X=m)
    (lt:η₁+η₁<η) (a:0<ε) :
    α.p (fun n=>Rebuilt (f n) (c₀ n) m (Z₀ n) β η₁ ε) := by
  obtain ⟨M,h,v⟩:=st.dried cp u lt
  exact st.rebuild cp b h v g eq rfl a

/-- A single finite frozen roster; not a uniform perturbation radius.
Each trial has its own inner filter and its own fixed roster. -/
structure Trial (V K:Type) [Field K] [LE K] [LT K] (A m:Nat) (β η:K) where
  inside : Ultra
  line : Nat→Ridgeway V K
  piece : Nat→Piece V
  map : Nat→Nat→V
  q : Mold K
  Z : Nat→V→Fin m→K
  still : Still A inside line piece map q
  columns : Damp inside piece (fun n=>(line n).x) Z β η

variable {tests:Nat→Trial V K A m β η}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K}

def Selected (tests:Nat→Trial V K A m β η) (α:Ultra) (idx:Nat→Nat)
    (X₁ Y₁:Nat→Nat→K) (W₁:Nat→Quad Nat→K×K) : Prop :=
  ∀δ:K,0<δ→α.p (fun n=>let j:=tests n
    Analogue A j.q (j.line (idx n)) (j.piece (idx n)) (j.map (idx n))
      (X₁ n) (Y₁ n) (W₁ n) δ)

open Meridian (tiny tiny_pos tiny_follows)

theorem Trial.select (cp:Supremum K) (tests:Nat→Trial V K A m β η)
    (P:Nat→Nat→Prop) (mark:∀i,(tests i).inside.p (P i)) :
    ∃idx X₁ Y₁ W₁,(∀i,P i (idx i)) ∧ ∀α,Selected tests α idx X₁ Y₁ W₁ := by
  have one (n:Nat) : ∃b, P n b ∧ ∃X Y W,
      Analogue A (tests n).q ((tests n).line b) ((tests n).piece b)
        ((tests n).map b) X Y W (tiny K n) :=
    Ultra.exists_at ((tests n).inside.both (mark n)
      ((tests n).still.probe (tiny_pos K n)))
  let id:=fun n=>choose (one n)
  have choices (n:Nat):∃X Y W,Analogue A (tests n).q ((tests n).line (id n))
      ((tests n).piece (id n)) ((tests n).map (id n)) X Y W (tiny K n):=
    (choose_spec (one n)).2
  let X:=fun n=>choose (choices n)
  let Y:=fun n=>choose (choose_spec (choices n))
  let W:=fun n=>choose (choose_spec (choose_spec (choices n)))
  refine ⟨id,X,Y,W,fun n=>(choose_spec (one n)).1,?_⟩
  intro α δ p
  apply α.more (tiny_follows (A:=α) cp δ p)
  intro n h
  have u:tiny K n≤δ:=by have:=h.2; grind only
  obtain ⟨a,b,c,d⟩:=choose_spec (choose_spec (choose_spec (choices n)))
  exact ⟨a,b,fun i m=>⟨(c _ m).1.widen u,(c _ m).2.widen u⟩,fun _ m=>(d _ m).widen u⟩

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Still.caps
#print axioms Aperture101.Burst.Meter.Still.probe
#print axioms Aperture101.Burst.Meter.Still.rebuild
#print axioms Aperture101.Burst.Meter.Still.refresh
#print axioms Aperture101.Burst.Meter.Trial.select

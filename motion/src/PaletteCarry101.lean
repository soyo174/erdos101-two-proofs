import PaletteMist101
import PaletteFailures101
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

/-- The fixed-grid order of limits. Every requested error is
allowed a different threshold for the original parent support. -/
def Sweeps (α:Ultra) (c₀:Nat→Piece V) (f:Nat→Ridgeway V K)
    (WW:Nat→Quad V→K×K) (A H r:Nat) :=
  ∀L:Nat,α.p (fun j=>∃s:List V,∃t:List (Quad V),∃d₀:K,∃Y:V→K,
    let p:=f j
    Arena s t p.x p.y p.Z A H ∧ ThinLines s (point p.x p.y) ∧
    (∀g∈p.P,AtMark s t p.x p.y p.Z (A:K) H g) ∧
    Gauge p.S p.P p.x p.y p.Z (A:K) d₀ Y (WW j) ∧
    L<(support s p.P).length ∧ (c₀ j).2⊆p.P ∧
    ∀e∈(c₀ j).2,∀g∈(c₀ j).2,Near r (post s t p.x p.y p.Z e) (post s t p.x p.y p.Z g))

theorem Sweeps.close (cp:Supremum K) (u:Sweeps α c₀ f WW A H r)
    (ep:0<ε) :
    α.p (fun j=>∀e∈(c₀ j).2,∀g∈(c₀ j).2,
      Box ε ((WW j g).1-(WW j e).1) ∧ Box ε ((WW j g).2-(WW j e).2)) := by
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
  apply α.more (u (curtain A H (pulse A N) r))
  rintro j ⟨s,t,d,Y,ar,thin,ok,g,b,sub,near⟩ e m g₁ f
  have y:=Gauge.contracts ar thin ok g b n (sub m) (sub f) (near _ m _ f)
  exact ⟨push _ y.1,push _ y.2⟩

def anchored (w:Quad V→K×K) (e:Quad V) (u:Mode V K) (i:V) :=
    u.v i - (w e).1 * u.u i

/-- A uniformly bounded near velocity on the mother becomes a soft
scalar on the child, even when the child shrinks arbitrarily fast. -/
theorem Sweeps.anchor (cp:Supremum K) (u:Sweeps α c₀ f WW A H r)
    (a:α.p (fun j=>seat j∈(c₀ j).2))
    (sub:α.p (fun j=>(c₀ j).1⊆(f j).S))
    (motion:Flicker α (fun j=>(f j).S) (fun j=>(f j).P) (fun j=>(f j).x) WW wave) :
    Faint α (fun j=>(c₀ j).1) (fun j=>(c₀ j).2) (fun j=>(f j).x)
      (fun j=>anchored (WW j) (seat j) (wave j)) := by
    obtain ⟨⟨B,b,bnd⟩,errors⟩:=motion
    refine ⟨⟨2*B,by grind only,?_⟩,?_⟩
    · apply α.more (α.both (u 0) (α.both sub (α.both a bnd)))
      rintro n ⟨⟨s,t,d,Y,ar,th,ok,g,_,rows,_⟩,labels,e,m⟩ i hi
      have h:=m _ (labels hi)
      have q:=((g.bounded _ (rows e)).1).prod h.1
      unfold anchored Box
      have z:=h.2
      unfold Box at z q
      grind only
    intro ε ep
    obtain ⟨δ,p,eq⟩:=Aperture101.scale_down (show 0<B+1 by grind only) ep
    apply α.more (α.both (u 0) (α.both a (α.both bnd (α.both (u.close cp p) (errors δ p)))))
    rintro n ⟨⟨s,t,d,Y,ar,th,ok,g,_,rows,_⟩,e,m,close,T,near⟩
    refine ⟨T,?_⟩
    intro j mj role
    have v:=near _ (rows mj) role
    have i:=Motion.Foyer.raw_chart g.raw
    have r:=((close _ e _ mj).1).prod (m _ (i.1 j (rows mj) role)).1
    unfold anchored Box
    unfold Box at v r
    grind only


omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inherit_faint (sub:α.p (fun n=>(c₀ n).1⊆(f n).S ∧ (c₀ n).2⊆(f n).P))
    (u:Faint α (fun n=>(f n).S) (fun n=>(f n).P) XX zz) :
    Faint α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) XX zz := by
  obtain ⟨⟨b,p,h⟩,t⟩:=u
  refine ⟨⟨b,p,α.more (α.both sub h) (fun _ v _ j=>v.2 _ (v.1.1 j))⟩,?_⟩
  intro ε ep
  apply α.more (α.both sub (t ε ep))
  rintro n ⟨v,S,o⟩
  exact ⟨S,fun _ z=>o _ (v.2 z)⟩

/-- Carry a child's own normalized height together with the inherited
columns. In particular no reciprocal of the child's diameter occurs. -/
theorem soft_frame
    (u:α.p (fun n=>Gauge (c₀ n).1 (c₀ n).2 (f n).x (f n).y (f n).Z (A:K)
      (p₀ n) (YY n) (WW n)))
    (extra:∀j:Fin m,Faint α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2)
      (fun n=>(f n).x) (fun n i=>Z₀ n i j))
    (test:α.p (fun n=>Checkpoint (c₀ n).1 (facade (f n).x (YY n) (Z₀ n)) η)) :
    ∃β:K,0<β ∧ Damp α c₀ (fun n=>(f n).x)
      (fun n=>facade (f n).x (YY n) (Z₀ n)) β η := by
  let L:Fin m→K:=fun j=>choose (extra j).1
  have all:=α.every (List.finRange m)
    (fun n j=>∀i∈(c₀ n).1,Box (L j) (Z₀ n i j))
    (fun j _=>(choose_spec (extra j).1).2)
  let roots:=((A:K)+1)::(List.finRange m).map L
  obtain ⟨b,_,mx⟩:=Radar.high (u:=roots) (by simp [roots]) (fun a:K=>a)
  have lo:(A:K)+1≤b:=mx _ List.mem_cons_self
  have hn:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at hn
  refine ⟨b,by grind only,?_,α.more (α.both u all) (fun n h=>
    facade_bound h.1 lo (fun i mi j=>(h.2 j (List.mem_finRange j) i mi).widen
      (mx _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange j)))))),test⟩
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨?_,?_,?_,fun j=>(extra j).2⟩
  · intro ε ep
    exact α.more u (fun _ _=>⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩)
  · intro ε ep
    exact α.more u (fun _ _=>⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩)
  intro ε ep
  apply α.more u
  intro n h
  refine ⟨WW n,?_⟩
  intro e me j
  dsimp only
  rw [h.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
  unfold Box
  grind only

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Sweeps.close
#print axioms Aperture101.Burst.Meter.Sweeps.anchor
#print axioms Aperture101.Burst.Meter.inherit_faint
#print axioms Aperture101.Burst.Meter.soft_frame

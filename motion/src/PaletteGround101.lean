import PaletteMargin101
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

/-- Restrict an original ambient chart to a designated genuine piece.
Only the marked rows and the roster change. -/
def occupy (p:Ridgeway V K) (b:Piece V) (u:Piece V→Prop) : Ridgeway V K :=
  ⟨b.1,b.2,p.x,p.y,p.Z,u⟩

/-- The readout uses the old approximate columns, not their as yet
unknown exact replacements. No accuracy bound on the inverse test
is required uniformly over different diagonals. -/
def Readout (A m:Nat) (f:Nat→Ridgeway V K)
    (child:Nat→Piece V) (Z₃:Nat→V→Fin (m+3)→K) : Prop :=
  let ss:=fun n=>(child n).1
  let tt:=fun n=>(child n).2
  let XX:=fun n=>(f n).x
  ∃α:Ultra,∃γ:K,0<γ ∧
    ∃p₀:Nat→K,∃YY:Nat→V→K,∃WW:Nat→Quad V→K×K,
    α.p (fun n=>Gauge (ss n) (tt n) (XX n) (f n).y (f n).Z (A:K)
      (p₀ n) (YY n) (WW n) ∧ Reserved m (Z₃ n) (YY n) (XX n) (ss n) γ) ∧
    ¬Thick α ss tt XX (m+3+1) ∧ Unwinds α ss tt XX YY WW

theorem Readout.promote (cp:Supremum K)
    (u:Readout A m (fun n=>occupy (f n) (c₀ n) (hot n)) child Z₃)
    (rev:∀n,Rebuilt (f n) (c₀ n) (m+3) (Z₃ n) β η (tiny K (id₁ n)))
    (grow:∀n,n≤id₁ n) (cap:0<β)
    (sh:∀n,Shines (c₀ n).2 (f n).x (f n).y (f n).Z)
    (sub:∀n,(child n).1⊆(c₀ n).1) :
    Stable A (fun n=>occupy (f n) (c₀ n) (hot n)) child := by
  obtain ⟨α,γ,k,d,Y,w,h,c,v⟩:=u
  obtain ⟨b,p,t⟩:=Aperture101.scale_down (show (0:K)<3 by grind) k
  have x:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at x
  let M:=((m+3:Nat):K)
  have pos:0<M:=by unfold M;grind
  obtain ⟨ρ,g,f₁⟩:=Aperture101.scale_down pos p
  obtain ⟨l,h₁⟩:=Sundial.arch cp ρ⁻¹
  have cut:α.p (fun n=>b+M*tiny K (id₁ n)<γ):=by
    apply α.tails
    refine ⟨l,?_⟩
    intro n hn
    have z:=cast_le (K:=K) (Nat.le_trans hn (grow n))
    have a:ρ⁻¹<((id₁ n+1:Nat):K):=by rw [Semiring.natCast_succ]; grind
    have w:=OrderedRing.mul_lt_mul_of_pos_left (show tiny K (id₁ n)<ρ from Meridian.invsmall g a) pos
    grind only
  let B:K:=(A:K)+1+2*β
  refine ⟨α,m+3,B,b,by unfold B;grind only,p,d,Y,w,?_,c,v⟩
  apply α.more (α.both h cut)
  rintro n ⟨⟨q,j⟩,small⟩
  exact ⟨(rev n).reserve (sh n) (sub n) q j p (Std.le_of_lt (tiny_pos K _))
    small (by unfold B;grind only) (by unfold B;grind only) _,q⟩

/-- An original sequence of mother rosters and possibly soft candidate
columns. The hot predicates may depend on the outer scale. Only the
joint score and each single diagonal matter; actual column rank is
not asked for in this definition. -/
def Ground (π:Motion.Beacon.Sample V K) (A m:Nat) (α:Ultra)
    (f:Nat→Ridgeway V K) (c₀:Nat→Piece V) (Z₃:Nat→V→Fin (m+3)→K) : Prop :=
  ∃H D d:Nat, 0<d ∧ ∃side delay:Nat→Nat,
    ∃hot:Nat→Nat→Piece V→Prop,∃ok:Nat→Nat→Prop,
    let tab:=fun j i=>occupy (f i) (c₀ i) (hot j i)
    (∀j,j≤side j ∧ 0<side j) ∧
    (∀j n,α.p (fun i=>ok j i ∧ Parked π A H D d (side j) n (tab j i))) ∧
    ∀b:Nat,∀i:Nat→Nat,(∀j,delay (b+j)≤i j)→(∀j,ok (b+j) (i j))→
    ∀a:Nat→Piece V,
      (∀j,let F:=tab (b+j) (i j); F.hot (a j) ∧ Native A H D d (side (b+j)) F (a j)) →
      Readout A m (fun j=>tab (b+j) (i j)) a (fun j=>Z₃ (i j))

theorem Ground.pasture (cp:Supremum K) (g:Ground π A m α f c₀ Z₃)
    (a:0<A) (b:0<β)
    (rev:α.p (fun i=>Rebuilt (f i) (c₀ i) (m+3) (Z₃ i) β η (tiny K i))) :
    Pasture π := by
  obtain ⟨H,D,d,p,side,delay,hot,ok,h₁,h₂,all⟩:=g
  let tab:=fun j i=>occupy (f i) (c₀ i) (hot j i)
  have take (j n:Nat): ∃i,n+delay j≤i ∧
      Rebuilt (f i) (c₀ i) (m+3) (Z₃ i) β η (tiny K i) ∧
      ok j i ∧ Parked π A H D d (side j) n (tab j i) :=
    Ultra.exists_at (α.both (α.tails ⟨n+delay j,fun _ z=>z⟩) (α.both rev (h₂ j n)))
  let i:=fun j n=>choose (take j n)
  have pick (j n:Nat): n+delay j≤i j n ∧
      Rebuilt (f (i j n)) (c₀ (i j n)) (m+3) (Z₃ (i j n)) β η (tiny K (i j n)) ∧
      ok j (i j n) ∧ Parked π A H D d (side j) n (tab j (i j n)) := choose_spec (take j n)
  refine ⟨A,H,D,d,a,p,side,fun j=>j,fun j n=>tab j (i j n),h₁,
    fun j n=>(pick j n).2.2.2,?_⟩
  intro z k late child m
  let j:=fun n=>i (z+n) (k n)
  have x:=all z j (fun n=>Nat.le_trans (Nat.le_add_left _ _) (pick (z+n) (k n)).1)
    (fun n=>(pick (z+n) (k n)).2.2.1) child m
  apply x.promote (f:=fun n=>f (j n)) (c₀:=fun n=>c₀ (j n))
    (hot:=fun n=>hot (z+n) (j n)) (id₁:=j) cp
    (fun n=>(pick (z+n) (k n)).2.1) _ b _ (fun n=>(m n).2.1)
  · intro n
    have h:=(pick (z+n) (k n)).1
    have g:z+n≤k n:=late n
    unfold j
    omega
  intro n
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_⟩:=(pick (z+n) (k n)).2.2.2
  exact w.sh

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Readout.promote
#print axioms Aperture101.Burst.Meter.Ground.pasture

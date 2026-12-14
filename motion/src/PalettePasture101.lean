import ApertureFoyerEcho101
import PaletteNormals101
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

def Stable (A:Nat) (f:Nat→Ridgeway V K) (c₀:Nat→Piece V) : Prop :=
  let ss:=fun i=>(c₀ i).1
  let tt:=fun i=>(c₀ i).2
  let X:=fun i=>(f i).x
  ∃α:Ultra,∃m:Nat,∃R η:K,0<R ∧ 0<η ∧
    ∃p₀:Nat→K,∃YY:Nat→V→K,∃WW:Nat→Quad V→K×K,
      α.p (fun j=>Budget m R η (f j) (c₀ j) ∧
        Gauge (ss j) (tt j) (X j) (f j).y (f j).Z (A:K) (p₀ j) (YY j) (WW j)) ∧
      ¬Thick α ss tt X (m+1) ∧ Unwinds α ss tt X YY WW

theorem same_shadow
    (read:α.p (fun j=>Gauge (c₀ j).1 (c₀ j).2 (f j).x (f j).y (f j).Z
      (A:K) (p₀ j) (YY j) (WW j))) :
    Shadow α (fun i=>(c₀ i).1) (fun i=>(c₀ i).2) (fun i=>(f i).x) YY
      (fun i=>(f i).x) YY WW WW ((A:K)+1) := by
  have nonneg:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at nonneg
  refine ⟨by grind,α.more read (fun _ h=>raw_chart h.raw),?_,
    α.more read (fun _ h _ m=>(h.bounded _ m).1),?_⟩
  · apply α.more read
    intro n g i m
    have z:=g.raw.bx i m
    refine ⟨?_,g.height i m⟩
    unfold Box at z ⊢
    grind only
  intro δ p
  have zero:∀a:K,Box δ (a-a):=by intro a;unfold Box;grind only
  exact α.all (fun _=>⟨fun _ _=>⟨zero _,zero _⟩,fun _ _=>zero _⟩)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- The exact parent columns restricted to each child, with no
passage to a limit and no change of their common lower bound. -/
theorem lateral (pp:0<R) (hp:0<η) (sub:∀i,(c₀ i).2⊆(f i).P)
    (load:α.p (fun i=>Budget m R η (f i) (c₀ i))) :
    ∃MM:Nat→V→Fin m→K, Pillars α (fun i=>(c₀ i).1) (fun i=>(c₀ i).2)
      (fun i=>(f i).x) MM R η := by
  have get (i:Nat):∃M:V→Fin m→K,Budget m R η (f i) (c₀ i)→
      (∀j,Scalar (c₀ i).2 (f i).x (fun k=>M k j)) ∧
      (∀z∈(c₀ i).1,∀j,Box R (M z j)) ∧ Checkpoint (c₀ i).1 M η := by
    by_cases b:Budget m R η (f i) (c₀ i)
    · obtain ⟨_,M,a,w,g⟩:=b
      refine ⟨M,fun _=>⟨?_,w,g⟩⟩
      intro j
      obtain ⟨s,t,z⟩:=a j
      exact ⟨s,t,fun _ k=>z _ (sub i k)⟩
    exact ⟨fun _ _=>0,fun m=>(b m).elim⟩
  exact ⟨fun i=>choose (get i),hp,pp,
    α.more load (fun i u=>(choose_spec (get i) u).1),
    α.more load (fun i u=>(choose_spec (get i) u).2.1),
    α.more load (fun i u=>(choose_spec (get i) u).2.2)⟩

theorem Stable.hit (cp:Supremum K)
    (h:Stable A f c₀)
    (parent:∀i,Raw (f i).S (f i).P (f i).x (f i).y (f i).Z (A:K))
    (sub:∀i,(c₀ i).1⊆(f i).S ∧ (c₀ i).2⊆(f i).P) :
    ∃i,Accepted (f i) (c₀ i) := by
  obtain ⟨α,m,R,η,p,hp,b,Y,w,u,v,q⟩:=h
  have h₁:=same_shadow (α.more u (fun _ d=>d.2))
  obtain ⟨M,h₂⟩:=lateral p hp (fun i=>(sub i).2) (α.more u (fun _ d=>d.1))
  obtain ⟨i,⟨⟨b₁,M₁,cl,_,check⟩,g⟩,a,d⟩:=Ultra.exists_at (α.both u (rigid cp h₁ h₂ v q))
  refine ⟨i,(Motion.Foyer.gauge g).mpr a,?_⟩
  exact Motion.Foyer.echo (raw_chart (parent i)).1 (sub i).1 (sub i).2 b₁ d cl hp check

/-- Positive score parents are chosen with their own mark supports
and true sublists. No second limit of fixed finite charts is imposed.
For each diagonal of hot children we may choose a different filter,
rank, set of exact columns, and quantization. -/
def Pasture (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat, 0<A ∧ 0<d ∧ ∃side:Nat→Nat,∃delay:Nat→Nat,
    ∃batch:Nat→Nat→Ridgeway V K,
    (∀j,j≤side j ∧ 0<side j) ∧ (∀j n,Parked π A H D d (side j) n (batch j n)) ∧
    ∀b:Nat,∀i:Nat→Nat,(∀j,delay (b+j)≤i j)→
    ∀a:Nat→Piece V,
      (∀j,let F:=batch (b+j) (i j); F.hot (a j) ∧ Native A H D d (side (b+j)) F (a j)) →
      Stable A (fun j=>batch (b+j) (i j)) a

def Pastures (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Pasture π

theorem Pasture.parade (cp:Supremum K) (p:Pasture π) : Parade π := by
  obtain ⟨A,H,D,d,pa,pd,side,delay,batch,ge,pk,all⟩:=p
  have d₁:0<D:=by
    obtain ⟨p,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b⟩:=pk 0 1
    apply Classical.byContradiction
    intro no
    rw [show D=0 by omega,Nat.zero_mul] at b
    have:=Nat.mul_pos p p
    omega
  refine ⟨A,H,D,d,pa,d₁,pd,?_⟩
  intro base
  let line:=fun j n=>(batch (base+j) n).sharp A H D d (side (base+j))
  have win:∃j,Hits (line j):=by
    apply Classical.byContradiction
    intro no
    have bad (j:Nat):∃n,delay (base+j)≤n ∧ ∃a,
        (line j n).hot a ∧ ¬Accepted (line j n) a := by
      apply Classical.byContradiction
      intro stop
      refine no ⟨j,?_⟩
      intro b a h
      refine ⟨delay (base+j),?_⟩
      apply Classical.byContradiction
      exact fun k=>stop ⟨_,Nat.le_add_left _ b,_,h _,k⟩
    let i:=fun j=>choose (bad j)
    let a:=fun j=>choose (choose_spec (bad j)).2
    have live(j:Nat):(line j (i j)).hot (a j)∧¬Accepted (line j (i j)) (a j):=
      choose_spec (choose_spec (bad j)).2
    have arrive:=all base i (fun j=>(choose_spec (bad j)).1) a (fun i=>(live i).1)
    obtain ⟨j,h⟩:=arrive.hit cp (fun j=>by
      obtain ⟨_,_,_,_,_,_,_,_,_,raw,_⟩:=pk (base+j) (i j)
      exact raw) (fun j=>⟨(live j).1.2.1,(live j).1.2.2.1⟩)
    exact (live j).2 h
  obtain ⟨j,jw⟩:=win
  exact ⟨side (base+j),Nat.le_trans (Nat.le_add_right _ j) (ge _).1,(ge _).2,
    line j,fun n=>(pk _ n).sharp,jw⟩

theorem opening_of_pastures (cp:Supremum K) (v:Pastures V K) : OpeningOne V K :=
  opening_of_parade (fun R D a b π p=>(v R D a b π p).parade cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Stable.hit
#print axioms Aperture101.Burst.Meter.Pasture.parade
#print axioms Aperture101.Burst.Meter.opening_of_pastures
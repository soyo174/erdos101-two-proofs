import PaletteArbour101
import ApertureFoyerTransfer101
import ApertureNumbers101
import ApertureSettling101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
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


variable {π:Motion.Beacon.Sample V K} {F₀:Ridgeway V K} {line:Nat→Ridgeway V K}
open Motion.Foyer (Accurate Spike)
open Motion.Beacon (rename)
open Motion.Ridge.Hull (Chart Size move)
open Array101.Harp (Scalar Key)
open Array101.Chime (hub)

open Germ (Ultra Follows bounded)
open Motion.Foyer (Reads Enough Proto)
variable {α:Ultra} {a₀:Nat→Piece V} {q₀:Mold K}
  {φ:Nat→Nat→V} {d₀:Nat→K} {Y:Nat→V→K} {w:Nat→Quad V→K×K}
  {l₀:List Nat} {t₀:List (Quad Nat)}

/-- A hot child genuinely occurring at the grid scale. These bounds
follow from the score selection, independently of the limiting rank. -/
def Native (A H D d r:Nat) (f:Ridgeway V K) (a:Piece V) : Prop :=
  a.1⊆f.S ∧ a.2⊆f.P ∧ Raw a.1 a.2 f.x f.y f.Z (A:K) ∧ Strong a.1 a.2 d ∧
    (∀i∈a.1,Used a.2 i) ∧ r*r≤D*a.2.length ∧ a.1.length≤budget A H*r

def Ridgeway.sharp (f:Ridgeway V K) (A H D d r:Nat) : Ridgeway V K :=
  {f with hot:=fun a=>f.hot a ∧ Native A H D d r f a}

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Parked.sharp (u:Parked π A H D d r N F₀) :
    Parked π A H D d r N (F₀.sharp A H D d r) := by
  obtain ⟨q,i,n,s,t,pi,a,sub,p,u,v,g,w,k,b,h,grid,clean,big,credit⟩:=u
  refine ⟨q,i,n,s,t,pi,a,sub,p,u,v,g,w,k,b,h,grid,clean,fun i j a m x=>big i j a m x.1,?_⟩
  apply Nat.le_trans credit
  apply Nat.mul_le_mul_left
  apply mass_mono
  intro p r
  apply picked_le (h.cut p).marks
  intro a ma yes
  obtain ⟨raw,st⟩:=(h.cut p).clean a ma
  have l:=(h.cut p).guests a ma
  have used:=((h.cut p).active a ma).2
  have m:a.2⊆F₀.P:=(l.2.trans List.filter_sublist).subset
  refine ⟨yes,?_,m,raw,st,used,big p r a ma yes,Nat.le_trans l.1.length_le (h.bound p)⟩
  intro i z
  obtain ⟨e,b,v⟩:=used i z
  exact incident_mem u.gr (m b) v

theorem Native.ready (a:0<A) (dd:D<r)
    (nc:Native A H D d r F₀ C) :
    2≤C.2.length ∧ 0<C.1.length ∧
    ∃d₀ Y w,Gauge C.1 C.2 F₀.x F₀.y F₀.Z (A:K) d₀ Y w := by
  obtain ⟨_,_,q,_,v,u,_⟩:=nc
  have two : 2≤C.2.length := by
    apply Classical.byContradiction
    intro m
    have z:=Nat.mul_le_mul_left D (show C.2.length≤1 by omega)
    have j:=Nat.le_mul_self r
    omega
  refine ⟨two,?_,fresh q a two v⟩
  obtain ⟨e,m⟩:=List.exists_mem_of_ne_nil C.2 (List.length_pos_iff.mp (by omega))
  exact List.length_pos_of_mem ((q.gr.g.vertices _ m).1)

/-- Exact list equality rather than a limiting incidence relation. -/
def FixedAt (s₀:List Nat) (t₀:List (Quad Nat)) (ρ:Nat→V)
    (a:Piece V) : Prop :=
  Accurate s₀ ρ ∧ a=(s₀.map ρ,t₀.map (rename ρ))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem decode (v:V) (q:FrameGraph s t (point x y)) :
    FixedAt (s.map (Germ.no s)) (t.map (Germ.rowMap (Germ.no s)))
      (Germ.readAt v s) (s,t) := by
  have b:=Germ.back v s
  constructor
  · intro i m j n
    obtain ⟨u,p,rfl⟩:=List.mem_map.mp m
    obtain ⟨w,z,rfl⟩:=List.mem_map.mp n
    rw [b _ p,b _ z]
    exact congrArg _
  · apply Prod.ext
    · simp only [List.map_map]
      exact (List.map_id _).symm.trans (List.map_congr_left (fun i m=>(b i m).symm))
    · simp only [List.map_map]
      exact (List.map_id _).symm.trans
        (List.map_congr_left (fun i m=>(Germ.rowBack b q m).symm))

structure Pattern (A:Nat) (α:Ultra) (line:Nat→Ridgeway V K)
    (a₀:Nat→Piece V) (l₀:List Nat) (t₀:List (Quad Nat))
    (φ:Nat→Nat→V) (d₀:Nat→K) (Y:Nat→V→K) (w:Nat→Quad V→K×K) : Prop where
  seen : Motion.Ridge.Hull.Seen l₀ t₀
  decoded : α.p (fun i=>FixedAt l₀ t₀ (φ i) (a₀ i))
  normalized : ∀i,Gauge (a₀ i).1 (a₀ i).2 (line i).x (line i).y (line i).Z (A:K)
    (d₀ i) (Y i) (w i)

theorem capture (α:Ultra) (a:0<A) (dd:D<r)
    (nc:∀j,Native A H D d r (line j) (a₀ j)) :
    ∃l₀ t₀ φ d₀ Y w,Pattern A α line a₀ l₀ t₀ φ d₀ Y w := by
  let σ := fun n=>Germ.no (a₀ n).1
  let l := fun n=>(a₀ n).1.map (σ n)
  let t := fun n=>(a₀ n).2.map (Germ.rowMap (σ n))
  have lim (n:Nat) := Germ.freeze (nc n).2.2.1.gr (nc n).2.2.2.2.2.2
  obtain ⟨l₀,_,p⟩:=α.some (Germ.tuples (List.range (budget A H*r)) (budget A H*r))
    (fun n u=>l n=u) (α.all fun n=>⟨_,(lim n).1,rfl⟩)
  obtain ⟨t₀,_,q⟩:=α.some (Germ.tuples (Germ.palette (List.range (budget A H*r)))
    ((budget A H*r)*(budget A H*r))) (fun n u=>t n=u) (α.all fun n=>⟨_,(lim n).2,rfl⟩)
  have h (n:Nat):=(nc n).ready a dd
  obtain ⟨v,_⟩:=List.exists_mem_of_ne_nil (a₀ 0).1 (List.length_pos_iff.mp (h 0).2.1)
  let φ:=fun n=>Germ.readAt v (a₀ n).1
  let d₀:=fun n=>choose (h n).2.2
  let Y:=fun n=>choose (choose_spec (h n).2.2)
  let w:=fun n=>choose (choose_spec (choose_spec (h n).2.2))
  refine ⟨l₀,t₀,φ,d₀,Y,w,?_,?_,fun n=>choose_spec (choose_spec (choose_spec (h n).2.2))⟩
  · obtain ⟨n,u,b⟩:=Ultra.exists_at (α.both p q)
    rw [←u,←b]
    have g:=Germ.rename_frame (Germ.back v _) (nc n).2.2.1.gr
    intro e m i
    have c:=g.g.vertices e m
    cases i <;> simp [name,l,σ,c]
  apply α.more (α.both p q)
  intro n u
  rw [←u.1,←u.2]
  exact decode v (nc n).2.2.1.gr

/-- Compact coordinates indexed by a fixed finite roster, with no
condition imposed on values off the roster. -/
theorem bounded_reads (cp:Supremum K) {f:Nat→I→K}
    (b:∀i∈l,α.p (fun n=>Box R (f n i))) : ∃g,Reads α l f g := by
  have ok (i:I) : ∃v:K,i∈l→Follows α (fun n=>f n i) v := by
    by_cases m:i∈l
    · obtain ⟨v,r⟩:=bounded cp (b i m)
      exact ⟨v,fun _=>r⟩
    exact ⟨0,fun n=>(m n).elim⟩
  exact ⟨fun i=>choose (ok i),fun i=>choose_spec (ok i)⟩

theorem limit_chart {L:Nat→V→K} {W:Quad V→K×K}
    (set:Motion.Ridge.Hull.Seen s t)
    (raw:α.p (fun n=>Chart s t (L n) (Y n) (w n)))
    (xx:Reads α s L x) (yy:Reads α s Y y)
    (ss:Reads α t (fun n e=>(w n e).1) (fun e=>(W e).1))
    (tt:Reads α t (fun n e=>(w n e).2) (fun e=>(W e).2)) : Chart s t x y W := by
  refine ⟨set,?_,?_⟩
  · intro e m f b
    have g:=α.more raw (fun _ q=>q.2.1 e m f b)
    exact ⟨Dial.compare (Meridian.follows_add (xx _ (set _ m .A)) (Follows.fixed α 1))
      (xx _ (set _ b .B)) (α.more g (fun _ h=>h.1)),
      Dial.compare (Meridian.follows_add (xx _ (set _ m .B)) (Follows.fixed α 1))
      (xx _ (set _ b .C)) (α.more g (fun _ h=>h.2.1)),
      Dial.compare (Meridian.follows_add (xx _ (set _ m .C)) (Follows.fixed α 1))
      (xx _ (set _ b .D)) (α.more g (fun _ h=>h.2.2))⟩
  intro e m i u
  have z:i∈s:=by
    rcases u with rfl|rfl|rfl|rfl
    · exact set _ m .A
    · exact set _ m .B
    · exact set _ m .C
    · exact set _ m .D
  have r:=Meridian.follows_add ((ss e m).prod (xx i z)) (tt e m)
  exact Germ.same_limit (yy _ z) (Dial.transfer r (α.more raw
    (fun _ a=>a.2.2 e m i u))) rfl

def Limits (α:Ultra) (line:Nat→Ridgeway V K)
    (φ:Nat→Nat→V) (Y:Nat→V→K) (w:Nat→Quad V→K×K) (q:Mold K) : Prop :=
  Reads α q.s (fun n=>(line n).x ∘ φ n) q.X ∧
  Reads α q.s (fun n=>Y n ∘ φ n) q.Y ∧
  Reads α q.t (fun n e=>(w n (rename (φ n) e)).1) (fun e=>(q.W e).1) ∧
  Reads α q.t (fun n e=>(w n (rename (φ n) e)).2) (fun e=>(q.W e).2)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pattern.genuine (p:Pattern A α line a₀ l₀ t₀ φ d₀ Y w) :
    α.p (fun n=>Gauge (l₀.map (φ n)) (t₀.map (rename (φ n)))
      (line n).x (line n).y (line n).Z (A:K) (d₀ n) (Y n) (w n)) := by
  apply α.more p.decoded
  intro i u
  have g:=p.normalized i
  rw [u.2] at g
  exact g

theorem Pattern.tight (cp:Supremum K) (p:Pattern A α line a₀ l₀ t₀ φ d₀ Y w) :
    ∃q:Mold K, q.s=l₀ ∧ q.t=t₀ ∧ Limits α line φ Y w q ∧ Chart q.s q.t q.X q.Y q.W := by
  have g:=p.genuine
  obtain ⟨x0,xx⟩:=bounded_reads cp (l:=l₀) (R:=(A:K))
    (f:=fun n=>(line n).x ∘ φ n)
    (fun i m=>α.more g (fun _ v=>v.raw.bx _ (List.mem_map_of_mem m)))
  obtain ⟨y0,yy⟩:=bounded_reads cp (l:=l₀) (R:=(A:K)+1)
    (f:=fun n=>Y n ∘ φ n)
    (fun i m=>α.more g (fun _ v=>v.height _ (List.mem_map_of_mem m)))
  obtain ⟨s0,ss⟩:=bounded_reads cp (l:=t₀) (R:=1)
    (f:=fun n e=>(w n (rename (φ n) e)).1)
    (fun i m=>α.more g (fun _ v=>(v.bounded _ (List.mem_map_of_mem m)).1))
  obtain ⟨t0,tt⟩:=bounded_reads cp (l:=t₀) (R:=1)
    (f:=fun n e=>(w n (rename (φ n) e)).2)
    (fun i m=>α.more g (fun _ v=>(v.bounded _ (List.mem_map_of_mem m)).2))
  refine ⟨⟨l₀,t₀,x0,y0,fun e=>(s0 e,t0 e)⟩,rfl,rfl,⟨xx,yy,ss,tt⟩,?_⟩
  exact limit_chart (w:=fun n=>w n ∘ rename (φ n)) p.seen
    (α.more g (fun _ v=>Motion.Foyer.chart_pull p.seen v.raw)) xx yy ss tt

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.capture
#print axioms Aperture101.Burst.Meter.Pattern.tight
#print axioms Aperture101.Burst.Meter.limit_chart

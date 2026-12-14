import PaletteScrape101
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

variable {cards:List (List (Quad V))}

theorem trim_small {a b:K} (p:0<a) (q:0<b) : ∃c:K,0<c ∧ c≤a ∧ c≤b := by
  by_cases h:a≤b
  · exact ⟨a,p,Std.le_refl _,h⟩
  exact ⟨b,q,by grind only,Std.le_refl _⟩

theorem select_strength (R β:K) (k:Nat):
    ∃γ:K,0<γ ∧ γ<1 ∧ ∀η:K,0<η→η≤γ→ballotBox R (η+(k:K)*(β*γ))<1 := by
  let a:=3*(2*R+1)
  let b:=a*((k:K)*β)
  have pa:=mag_nonneg a
  have pb:=mag_nonneg b
  obtain ⟨γ,p,x⟩:=Aperture101.scale_down (show 0<rad a+rad b+2 by grind only)
    (show (0:K)<1 by grind only)
  have v:=OrderedRing.mul_nonneg pa (Std.le_of_lt p)
  have w:=OrderedRing.mul_nonneg pb (Std.le_of_lt p)
  refine ⟨γ,p,by grind only,?_⟩
  intro η hp l
  have qa:=OrderedRing.mul_le_mul_of_nonneg_right
    ((rad_box _ _).mp (Std.le_refl (rad a))).2 (Std.le_of_lt hp)
  have qb:=OrderedRing.mul_le_mul_of_nonneg_right
    ((rad_box _ _).mp (Std.le_refl (rad b))).2 (Std.le_of_lt p)
  have ya:=OrderedRing.mul_le_mul_of_nonneg_left l pa
  rw [show ballotBox R (η+(k:K)*(β*γ))=a*η+b*γ by unfold ballotBox tailBox b a;grind only]
  grind only

theorem select_angle (cp:Supremum K) (R:K) (u A:Nat) (pe:0<ε):
    ∃δ:K,radial A δ ∧ 2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1 ∧ R*δ≤ε ∧
      ∃N:Nat,0<N ∧ (A:K)≤δ*(N:K):=by
  let a:K:=(flap A:K)
  let b:K:=2*(2+8*(A:K)*1)*a
  let c:K:=2*(2+8*(A:K)*(u:K))*a
  have pa:=mag_nonneg a
  have pb:=mag_nonneg b
  have pc:=mag_nonneg c
  have pr:=mag_nonneg R
  obtain ⟨t,tp,t₁,t₂⟩:=trim_small pe (show (0:K)<1 by grind only)
  obtain ⟨δ,p,x⟩:=Aperture101.scale_down
    (show 0<rad a+rad b+rad c+rad R+1 by grind only) tp
  have m (z:K):=OrderedRing.mul_nonneg (mag_nonneg z) (Std.le_of_lt p)
  have v:=m a
  have w:=m b
  have y:=m c
  have z:=m R
  have sm' (v:K) : v*δ≤rad v*δ:=
    OrderedRing.mul_le_mul_of_nonneg_right ((rad_box _ _).mp
      (Std.le_refl (rad v))).2 (Std.le_of_lt p)
  have ha:=sm' a
  have hb:=sm' b
  have hc:=sm' c
  have hr:=sm' R
  refine ⟨δ,⟨p,show a*δ<1 by grind only,show b*δ≤1 by grind only⟩,
    show c*δ≤1 by grind only,by grind only,?_⟩
  obtain ⟨q,pq,j⟩:=Aperture101.scale_down p (show (0:K)<(A:K)+1 by grind only)
  obtain ⟨N,l⟩:=Sundial.arch cp q
  have xN:=OrderedRing.mul_lt_mul_of_pos_left l p
  refine ⟨N,?_,by grind only⟩
  cases N with
  | zero=>rw [Semiring.natCast_zero] at l;grind only
  | succ _=>omega

theorem select_margins (cp:Supremum K) (pg:0<γ) (pe:0<ε) (u A k:Nat):
    ∃δ η ξ:K,0<η ∧ η≤γ ∧ 0<ξ ∧ η+8*((A:K)+1)*((A:K)+1)*δ+(k:K)*ξ≤ε ∧
      radial A δ ∧ 2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1 ∧
      ∃N:Nat,0<N ∧ (A:K)≤δ*(N:K):=by
  obtain ⟨ξ,p,h⟩:=Aperture101.scale_down (show (0:K)<(k:K)+2 by grind only) pe
  obtain ⟨η,q,i,j⟩:=trim_small pg p
  obtain ⟨δ,rd,nr,l,b⟩:=select_angle cp (8*((A:K)+1)*((A:K)+1)) u A p
  exact ⟨δ,η,ξ,q,i,p,by grind only,rd,nr,b⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem find_shortfall
    (b:¬Holds α ws c₀ dir) :
    ∃d J:Nat,0<d ∧ 0<J ∧ ∀η:K,0<η→∀N:Nat,
      ∃r:Nat,N≤r ∧ α.p (fun i=>¬Loss (ws i) d r J (c₀ i) (Pass (ws i) (dir i) η)) := by
  apply Classical.byContradiction
  intro no
  apply b
  intro d J dp jp
  apply Classical.byContradiction
  intro empty
  apply no
  refine ⟨d,J,dp,jp,?_⟩
  intro η ep N
  apply Classical.byContradiction
  intro none
  apply empty
  refine ⟨η,ep,N,?_⟩
  intro r nr
  exact (α.side _).resolve_right (fun t=>none ⟨r,nr,t⟩)

theorem Band.shortfall (z:Band α ws c₀ p₀ YY WW Z₀ ζ) (cp:Supremum K)
    (t:Mild α ws c₀ dir) (b:¬Holds α ws c₀ dir) :
    Concentrates α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) WW dir := by
  obtain ⟨d,J,dp,_,h⟩:=find_shortfall b
  obtain ⟨β,_,_,p⟩:=t
  obtain ⟨γ,pg,eg,st⟩:=select_strength (A:K) β k
  obtain ⟨G,n,B₀,rate⟩:=fix_rates A (budget A H) (budget A H*d) J
  refine ⟨B₀,rate.positive,γ,pg,?_⟩
  intro ε pe m u pm _
  obtain ⟨δ,η,ξ,hp,he,px,low,rd,nr,N,pn,ang⟩:=select_margins cp pg pe u A k
  let R:=4*J*m*(9*(budget A H*d))*toll2 A G N*(budget A H*budget A H)
  let v:=R+5
  have pv:4<v:=by omega
  have bill:R≤v*v:=Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨r,hr,bad⟩:=h η hp (v*d)
  have pr:v≤r:=Nat.le_trans (Nat.le_mul_of_pos_right _ dp) hr
  have pk:v≤r/d:=(Nat.le_div_iff_mul_le dp).mpr hr
  apply α.more (α.both bad (α.both (p r _ px)
    (α.both (z.close cp r pe) (α.both (z.many v) (z.grows 1)))))
  rintro i ⟨a,b,c,h,j,l⟩
  exact scrape (z.member i) j h pv pr pk dp rate bill pm rd pn ang nr b c (st _ hp he) eg low a

/-- Only real normalized sheets enter this last question; the
original ambient grid, prices and all choices of child gauges have
disappeared. -/
def Dispersion (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{m:Nat} {α:Ultra} {ss:Nat→List V} {tt:Nat→List (Quad V)}
    {X Y Y₀:Nat→V→K} {W W₀:Nat→Quad V→K×K} {p:Nat→K}
    {Z:Nat→V→Fin m→K} {R η:K} {d:Nat},1≤R→0<d→0<η→
    (∀N:Nat,α.p (fun n=>N≤(ss n).length))→
    α.p (fun n=>Gauge (ss n) (tt n) (X n) (Y₀ n) (W₀ n) R (p n) (Y n) (W n))→
    α.p (fun n=>Strong (ss n) (tt n) d)→
    (∀j,Faint α ss tt X (fun n i=>Z n i j))→
    α.p (fun n=>Checkpoint (ss n) (facade (X n) (Y n) (Z n)) η)→
    (¬Concentrates α ss tt X W (fun n _=>Z n)) ∧
    (∀wave:Nat→Mode V K,Flicker α ss tt X W wave→Remote α ss tt X Y wave→
       ¬Concentrates α ss tt X W (combined W Z wave))

theorem Dispersion.adherence (cp:Supremum K) (x:Dispersion V K) : Adherence V K := by
  intro π A H Q H₀ k α ws c g beam
  apply Classical.byContradiction
  intro fail
  have y:=beam.mild cp
  cases beam with
  | plain u=>
    exact (x u.cast u.strong u.pos (u.grows.size u.member) u.gauge u.force u.extras u.check).1
      (u.shortfall cp y fail)
  | active u f b=>
    exact (x u.cast u.strong u.pos (u.grows.size u.member) u.gauge u.force u.extras u.check).2
      _ f b (u.shortfall cp y fail)

theorem opening_of_dispersion (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (p:Dispersion V K) : OpeningOne V K :=
  opening_of_adherence law cg bar cp (p.adherence cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.trim_small
#print axioms Aperture101.Burst.Meter.select_strength
#print axioms Aperture101.Burst.Meter.select_angle
#print axioms Aperture101.Burst.Meter.select_margins
#print axioms Aperture101.Burst.Meter.find_shortfall
#print axioms Aperture101.Burst.Meter.Band.shortfall
#print axioms Aperture101.Burst.Meter.Dispersion.adherence
#print axioms Aperture101.Burst.Meter.opening_of_dispersion
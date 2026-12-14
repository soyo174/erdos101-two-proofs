import PaletteWave101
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

/-- The diameter chart and the zero-based unit-height chart are
equivalent; the lower bound uses the basic inverse test. -/
theorem Gauge.hone (h:Gauge s t x y Z R d₀ Y w) :
    ∃u v:K,0<u ∧ u≤R+1 ∧ u*v=1 ∧
      Raw s t x (altitude x Y 0 0 v) (datum w 0 0 v) R ∧
      Height s t x (altitude x Y 0 0 v) (datum w 0 0 v) ∧
      ∀c η:K,Box η (u*c)→Box (ballotBox R η) c:=by
  obtain ⟨u,l,p,q⟩:=extreme Y s
  have b:0<u:=by
    have a:=(h.basic 0 0 1 u (fun i t=>by
      rw [show 0+0*x i+1*Y i=Y i by grind only]
      exact p i t)).2.2
    apply Std.not_le.mp
    intro n
    rw [show u=0 by grind only] at a
    unfold Box ballotBox tailBox at a
    grind only
  obtain ⟨i,m,t⟩:=q.resolve_left (by grind only)
  have z:=h.height _ m
  obtain ⟨v,ov,j⟩:=Aperture101.scale_down b (show (0:K)<1 by grind only)
  have j':u*v=1:=by grind only
  refine ⟨u,v, b,by unfold Box at z;grind only,j',elevate h.raw _ _ _ (by grind only),⟨?_,?_,?_⟩,?_⟩
  · intro i m
    unfold altitude
    rw [show (Y i-0*x i-0)*v=v*Y i by grind only]
    exact Reed.rescale ov (by grind only) (p _ m)
  · obtain ⟨e,n,f⟩:=h.base
    exact ⟨e,n,by unfold datum;rw [f];apply Prod.ext <;> dsimp <;> grind only⟩
  · exact ⟨i,m,by unfold altitude;grind only⟩
  intro c η l
  apply (h.basic 0 0 c η ?_).2.2
  intro i z
  rw [show 0+0*x i+c*Y i=Y i*c by grind only,←rad_box,mag_mul]
  rw [←rad_box,mag_mul,show rad u=u by unfold rad;grind only] at l
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right
    ((rad_box _ _).mpr (p _ z)) (mag_nonneg c)) l

theorem gauge_near (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R ζ:K) (d B₀:Nat) (rp:1≤R) (lp:0≤ζ)
    (dp:0<d) (bp:0<B₀) (ep:0<ε) :
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y Y U₁ V₁:V→K} {Z w S₁:Quad V→K×K} {d₀:K},
      N≤s.length→Gauge s t x y Z R d₀ Y w→Strong s t d→
      Ripple.Near t x U₁ V₁ w S₁ δ→(∀i∈s,low U₁ V₁ ζ i)→
      ∀i:Role,s.length*s.length≤B₀*count t (fun e=>low U₁ V₁ δ (name i e))→
      ∀i∈s,low U₁ V₁ ε i := by
  obtain ⟨ξ,t,z⟩:=Aperture101.scale_down (show 0<3*(2*R+1) by grind only) ep
  have l:ξ≤ε:=by
    have :=OrderedRing.mul_le_mul_of_nonneg_right rp (Std.le_of_lt t)
    grind only
  let C:=(R+1)*ζ+1
  have u:=OrderedRing.mul_le_mul_of_nonneg_right rp lp
  have cap:1≤C:=by unfold C;grind only
  obtain ⟨N,np,η,q,p⟩:=complete_near law cg bar cp R C d B₀ rp cap dp bp t
  obtain ⟨δ,dp,e⟩:=Aperture101.scale_down (show 0<R+1 by grind only) q
  have pt:δ≤η:=by
    have:=OrderedRing.mul_le_mul_of_nonneg_right rp (Std.le_of_lt dp)
    grind only
  refine ⟨N,np,δ,dp,?_⟩
  intro s t x y Y U₁ V₁ Z w S₁ d₀ sz g str h a i hi
  obtain ⟨u,v,pu,o,j,g',hw,c⟩:=g.hone
  let L:=fun i=>u*U₁ i
  have h':Ripple.Near t x L V₁ (datum w 0 0 v) S₁ η:=by
    intro e m i
    have eq: (datum w 0 0 v e).1 * L (name i e) = (w e).1 * U₁ (name i e):=by
      unfold datum L
      dsimp
      grind only
    rw [eq]
    exact (h e m i).widen pt
  have l' {a b:K} (m:0≤a) (u₁:(R+1)*a≤b) (u₂:a≤b) (i:V) (k:low U₁ V₁ a i) :
      low L V₁ b i := by
    have y:Box (R+1) u:=by unfold Box;grind only
    exact ⟨(y.prod k.1).widen u₁,k.2.widen u₂⟩
  have l₂:=p sz g' hw str h'
    (fun i m=>l' lp (by unfold C;grind only) (by unfold C;grind only) _ (a i m)) i
    (Nat.le_trans hi (Nat.mul_le_mul_left _ (Hol.count_mono t
      (fun e _=>l' (Std.le_of_lt dp) (by grind only) pt (name i e)))))
  intro i m
  obtain ⟨b,h⟩:=l₂ i m
  exact ⟨(c _ _ b).widen (by unfold ballotBox tailBox;grind only),h.widen l⟩

/-- A fixed positive fraction does not have to be hit simultaneously
at every precision, nor must the same physical labels recur. -/
def Contact (α:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (rr:Nat→Mode V K):Prop:=
  ∃j:Role,∃B:Nat,0<B ∧ ∀δ:K,0<δ→
    α.p (fun n=>(ss n).length*(ss n).length≤B*count (tt n)
      (fun e=>low (rr n).u (rr n).v δ (name j e)))

theorem Contact.zero (h:Contact α ss tt wave)
    (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (dp:0<d)
    (q:α.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (p₀ n) (YY n) (WW n)))
    (g:α.p (fun n=>Strong (ss n) (tt n) d)) (l:∀N:Nat,α.p (fun n=>N≤(ss n).length))
    (r:Flicker α ss tt XX WW wave) :
    ∀ε:K,0<ε→α.p (fun n=>Size (ss n) (wave n) ε):=by
  obtain ⟨i,B,b,h⟩:=h
  obtain ⟨⟨ζ,k,a⟩,u⟩:=r
  intro ε e
  obtain ⟨N,_,δ,p,y⟩:=gauge_near law cg bar cp R ζ _ _ rp k dp b e
  apply α.more (α.both (l N) (α.both q (α.both g (α.both (u _ p) (α.both a (h _ p))))))
  rintro n ⟨m,j,v,⟨_,t⟩,o,h⟩
  exact y m j v t o i h

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Gauge.hone
#print axioms Aperture101.Burst.Meter.gauge_near
#print axioms Aperture101.Burst.Meter.Contact.zero
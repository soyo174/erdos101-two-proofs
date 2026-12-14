import PaletteEstates101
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

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}

/-- Bounding a centre's residual radius needs no estimates from
a successively smaller chart: take the full incident support of P. -/
theorem Edge.charge (ar:Arena E P x y Z A G)
    (ed:Edge E x y Z k e (h e))
    (many : k≤(support E P).length)
    (diam : ∀g∈P,ClosePair Z e g d₀) :
    h e ≤ ((A:K)+1)*d₀ := by
  refine ed.2 _ (Nat.le_trans many ((cell ar.graph.nv).length_le_of_subset ?_))
  intro i m
  obtain ⟨u,g,v,q⟩ := mem.mp m
  exact mem.mpr ⟨u,radius_bound ar v (diam g v) q⟩

/-- Keep the whole mother gauge rather than each child's gauge. -/
theorem Sample.centered
    (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (cr:Crown E P U B x y Z h A G N k δ) (sub : U⊆P)
    (ar:Arena E P x y Z A G) (many:k≤(support E P).length)
    (g:Gauge S P x y Z (A:K) d₀ Y w) (pd:0<δ)
    (ml:l₀∈D₀) (used:Used (page l₀) i) :
    Box (2*((A:K)+1)*((A:K)+1)*δ) (Y i-Radar.val w l₀.1 (x i)) := by
  have a := sm.center _ ml
  have ed := (cr.edge _ a).1
  have m := sub (cr.sub a)
  have h₁ := ed.charge ar many (g.diameter _ m)
  obtain ⟨f,q,v⟩ := used
  have u := radius_bound ar (sub (sm.single _ ml _ q).1) (sm.small _ ml _ q) v
  have a' : 0≤(A:K) := by have := cast_le (K:=K) (Nat.zero_le A);grind
  have bill := OrderedRing.mul_le_mul_of_nonneg_left h₁
    (OrderedRing.mul_nonneg (show 0≤(A:K)+1 by grind) (Std.le_of_lt pd))
  unfold residual rad at u
  rw [g.parents _ m i] at u
  unfold Box
  exact ⟨cancel g.positive (by grind),cancel g.positive (by grind)⟩

def meeting (x Y:V→K) (i j:V) :=
  (cross x Y i j,Y i-cross x Y i j*x i)

theorem meeting_hits (g:1≤R*rad (x j-x i)) :
    Y i=(meeting x Y i j).1*x i+(meeting x Y i j).2 ∧
    Y j=(meeting x Y i j).1*x j+(meeting x Y i j).2 := by
  have ne:x j-x i ≠0:=by intro h; unfold rad at g;rw [h,if_pos (show (0:K)≤0 by grind)] at g;grind
  have u:=Field.inv_mul_cancel ne
  unfold meeting cross
  simp only
  grind

theorem meeting_near (g:1≤R*rad (x j-x i)) (pr:0≤R)
    (mi:Box ε (Y i-Radar.val w e (x i))) (mj:Box ε (Y j-Radar.val w e (x j)))
    (bx:Box (A:K) (x i)) :
    Box (2*R*ε) ((meeting x Y i j).1-(w e).1) ∧
    Box ((1+2*(A:K)*R)*ε) ((meeting x Y i j).2-(w e).2) := by
  let s:=(meeting x Y i j).1
  let t:=(meeting x Y i j).2
  have a:Y i=s*x i+t:=(meeting_hits (Y:=Y) g).1
  have b:Y j=s*x j+t:=(meeting_hits (Y:=Y) g).2
  have k : rad (s-(w e).1)*rad (x j-x i) ≤ 2*ε := by
    rw [←mag_mul]
    unfold Box Radar.val at mi mj
    unfold rad
    grind
  have h:=OrderedRing.mul_le_mul_of_nonneg_left g (mag_nonneg (s-(w e).1))
  have n:=OrderedRing.mul_le_mul_of_nonneg_left k pr
  have h₁:rad (s-(w e).1)≤2*R*ε:=by grind
  have h₂:Box (2*R*ε) (s-(w e).1):=(rad_box _ _).mp h₁
  have m:=Box.prod h₂ bx
  refine ⟨h₂,?_⟩
  change Box _ (t-(w e).2)
  unfold Box Radar.val at mi
  unfold Box at m ⊢
  grind

/-- The angle estimate applies to any two incident labels on the
page, not only pairs in the same marked row. -/
theorem Sample.intersection
    (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (cr:Crown E P U B x y Z h A G N k δ) (sub:U⊆P)
    (ar:Arena E P x y Z A G) (many:k≤(support E P).length)
    (g:Gauge S P x y Z (A:K) d₀ Y w) (pd:0<δ)
    (ml:l₀∈D₀) (both:present page i j l₀)
    (gap:1≤R*rad (x j-x i)) (pr:0≤R) :
    let ε:=2*((A:K)+1)*((A:K)+1)*δ
    Box (2*R*ε) ((meeting x Y i j).1-(w l₀.1).1) ∧
    Box ((1+2*(A:K)*R)*ε) ((meeting x Y i j).2-(w l₀.1).2) := by
  have di:=sm.centered cr sub ar many g pd ml both.1
  have dj:=sm.centered cr sub ar many g pd ml both.2
  obtain ⟨f,b,u⟩:=both.1
  exact meeting_near gap pr di dj (ar.box _ (incident_mem ar.graph (sub (sm.single _ ml _ b).1) u))

theorem small_denominator (h:1≤(u:K)*η) :
    ∃v:Nat,0<v ∧ v≤u ∧ 1≤(v:K)*η ∧ (v:K)*η≤1+η := by
  induction u with
  | zero=>grind
  | succ u ih=>
    by_cases l:1≤(u:K)*η
    · obtain ⟨v,a,b,c,d⟩:=ih l
      exact ⟨v,a,by omega,c,d⟩
    exact ⟨u+1,by omega,Nat.le_refl _,h,by rw [Semiring.natCast_succ];grind⟩

/-- Uniform angular compensation. The thinning aperture may depend
on u, but the RHS does not. The role of each label is arbitrary. -/
theorem Sample.compensated
    (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (bx:∀i∈E,Box (A:K) (x i)) (ie:i∈E) (je:j∈E) (pd:0<δ)
    (gap:1≤(u:K)*rad (x j-x i)) (small:2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1) :
    rad (x j-x i)*((part D₀ (present page i j)).length:K) ≤
      (1+2*(A:K))*((strips A (flap A)*(9*M):Nat):K) := by
  obtain ⟨v,av,bv,lo,hi⟩:=small_denominator gap
  have an:=cast_le (K:=K) (Nat.zero_le A)
  have fn:=cast_le (K:=K) (Nat.zero_le (flap A))
  have p:0≤8*(A:K)*(flap A:K)*δ := by
    rw [Semiring.natCast_zero] at an fn
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (by grind) an) fn) (Std.le_of_lt pd)
  have paid:2*(2+8*(A:K)*(v:K))*(flap A:K)*δ≤1 := by
    have:=OrderedRing.mul_le_mul_of_nonneg_left (cast_le bv) p
    grind
  have u₁ := sm.angular i ie j v av lo paid
  rw [show strips A (flap A)*v*(9*M)=v*(strips A (flap A)*(9*M)) by ac_rfl] at u₁
  have count := cast_le (K:=K) u₁
  rw [Semiring.natCast_mul] at count
  have first:=OrderedRing.mul_le_mul_of_nonneg_left count (mag_nonneg (x j-x i))
  have gap' : (v:K)*rad (x j-x i)≤1+2*(A:K) := by
    have x₀:=bx i ie
    have x₁:=bx j je
    unfold Box at x₀ x₁
    unfold rad at hi ⊢
    grind
  have second :=OrderedRing.mul_le_mul_of_nonneg_right gap'
    (show (0:K)≤((strips A (flap A)*(9*M):Nat):K) by simpa only [Semiring.natCast_zero] using
      (cast_le (K:=K) (Nat.zero_le (strips A (flap A)*(9*M)))))
  rw [show rad (x j-x i)*((v:K)*((strips A (flap A)*(9*M):Nat):K)) =
    (v:K)*rad (x j-x i)*((strips A (flap A)*(9*M):Nat):K) by grind only] at first
  exact Std.le_trans first second

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Sample.centered
#print axioms Aperture101.Burst.Meter.Sample.intersection
#print axioms Aperture101.Burst.Meter.Sample.compensated

import PaletteBrood101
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

/-- A roster carrying the maximum simultaneous price available at
one fixed residual level (the residual may tend to zero on a diagonal). -/
def stamped (p:Mint π A H Q H₀ k i₀ s t x y Z F)
    (B:Nat) (β η ε:K) : Runway π A H Q H₀ :=
  ⟨k,i₀,s,t,x,y,Z,F,worth B β η ε x,p⟩

def Runway.certified (w:Runway π A H Q H₀) (B:Nat) (β η ε:K) : Prop :=
  w.value=worth B β η ε w.x

def Runway.slot_child (u:Paying w₀ d r) (p:Point) :=
  w₀.F.flatMap (open_at p u.cuts u.take)

theorem Paying.live (u:Paying w₀ d r) (pd:0<d) (pr:0<r)
    (pk:4≤r/d) (p:Point) :
    Mint π A H d d r w₀.slot w₀.s w₀.t w₀.x w₀.y w₀.Z (Runway.slot_child u p) :=
  w₀.paid.sisters.issue u.district pr pk p u.take w₀.paid.origin
    (Nat.le_of_lt (Nat.lt_mul_div_succ _ pd))

theorem average_bid {v₁:Nat}  (pd:0<d) (full:fence v₀ r≤k)
    (pr:0<r) (lim:n=(k/r+2)*(k/r+2)) (z:0<n)
    (cap:M*W*tally A H≤d) (due:gross≤tally A H*(k*k))
    (pct:v₀*(k*k)≤M*u+v*(k*k)) (bill:2*d*u≤2*d*(n*v₁)+W*gross) :
    v₀*(r*r)≤M*v₁+(v+2)*(r*r) := by
  obtain ⟨w,_,f⟩:=mesh_limits pr full lim
  have x:=Nat.mul_le_mul_left (M*W) due
  have y:=Nat.mul_le_mul_right (k*k) cap
  have c:=Nat.mul_le_mul_left (2*d) pct
  have b:=Nat.mul_le_mul_left M bill
  have h:=Nat.mul_le_mul_left (2*d) f
  have z₁:=Nat.mul_le_mul_left d w
  have e:=Nat.mul_le_mul_left (2*d*(v+2)) w
  apply Nat.le_of_mul_le_mul_left (c:=2*d*n) _ (Nat.mul_pos (by omega) z)
  grind only

theorem Paying.best (u:Paying w₀ d r) (pr:0<r) (pd:0<d)
    (m:Settled w₀ W M v₀ v) (h:u.ready B₀ β η ε) (j:u.frugal)
    (d₂:M*W*tally A H≤d) (full:fence v₀ r≤w₀.side) :
    ∃p∈u.grid,v₀*(r*r)≤M*wages B₀ β η ε w₀.x (Runway.slot_child u p)+(v+2)*(r*r) := by
  have nz:0<u.grid.length:=by rw [u.len];exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨p,z,w⟩:=w₀.paid.sisters.best u.district pr u.grid (List.ne_nil_of_length_pos nz)
    u.cover u.take m.cap
  refine ⟨p,z,Nat.le_trans (average_bid pd full pr u.len nz d₂ (u.bill j pr full)
    m.score w) ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left M (h p z).lower) _

/-- A child whose inherited charge was low is nevertheless worth
at least the three normalization coordinates. -/
theorem Gauge.basic_coupon (g:Gauge s t x y Z (A:K) d₀ Y w)
    (b:3≤B₀) (u:(A:K)+1≤β) (v:ballotBox (A:K) η≤1) (ep:0<ε) :
    Coupon B₀ β η ε x (s,t) 3 := by
  let W:V→Fin 0→K:=fun _ _=>0
  have sm:=facade_bound (J₁:=W) g u (fun _ _ j=>Fin.elim0 j)
  refine ⟨b,.inr ⟨facade x Y W, sm,?_,?_⟩⟩
  · intro a
    obtain ⟨b,p,rfl⟩:=leadIn_eta a
    obtain ⟨c,p,rfl⟩:=leadIn_eta p
    obtain ⟨d,p,rfl⟩:=leadIn_eta p
    intro h
    change ∀i∈s,Box η (dot _ (trio b c d p)) at h
    have eq (i:V) : dot (W i) p=0:=by rfl
    simp only [facade_dot,eq,Semiring.add_zero] at h
    obtain ⟨m,r,j⟩:=g.basic _ _ _ _ h
    simp only [leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
    exact ⟨m.widen v,r.widen v,j.widen v,fun i=>Fin.elim0 i⟩
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩,
          ⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩,⟨w,?_⟩,fun i=>Fin.elim0 i⟩
  intro e me j
  dsimp only
  rw [g.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
  unfold Box
  grind only

theorem raise_limits (A:Nat) (η β:K) (ep:0<η) :
    ∃γ ξ:K,0<γ ∧ 0<ξ ∧ β≤γ ∧ ξ≤η ∧ (A:K)+1≤γ ∧ ballotBox (A:K) ξ≤1 := by
  have h:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at h
  obtain ⟨γ,p,q⟩:∃γ:K,β≤γ ∧ (A:K)+1≤γ:=by
    rcases Std.le_total (a:=β) (b:=(A:K)+1) with v|v
    · exact ⟨_,v,Std.le_refl _⟩
    exact ⟨_,Std.le_refl _,v⟩
  have l:0<3*(2*(A:K)+1):=by grind only
  obtain ⟨δ,d,c⟩:=Aperture101.scale_down l (show (0:K)<1 by grind)
  rcases Std.le_total (a:=δ) (b:=η) with ze|ze
  · exact ⟨γ,δ,by grind only,d,p,ze,q,by unfold ballotBox tailBox;grind only⟩
  have b:=OrderedRing.mul_le_mul_of_nonneg_left ze (Std.le_of_lt l)
  exact ⟨γ,η,by grind only,ep,p,Std.le_refl _,q,by unfold ballotBox tailBox;grind only⟩

/-- This exact member of the ledger may be used as a mother. Its
allowance is measured in integer fractions of the common area. -/
structure Prize (w:Runway π A H Q H₀) (C:Piece V) (G B M v₀ v:Nat)
    (β η ε:K) : Prop where
  side : 0<w.side
  member : C∈w.F
  weight : Broad G w.side C
  priced : w.certified B β η ε
  score : Settled w (2*B) M v₀ v
  lo : 3≤stamp_value B β η ε w.x C
  hi : stamp_value B β η ε w.x C<B

theorem first_award (p:Mint π A H d d r i₀ s t x y Z F) (ps:0<r)
    (rich:M*(2*B₀)*budget A H<G*(v₀-v))
    (z:v₀*(r*r)≤M*wages B₀ β η ε x F+v*(r*r))
    (u:3≤B₀) (cap:(A:K)+1≤β) (inv:ballotBox (A:K) η≤1) (ep:0<ε)
    (width:4*d<r)
    (barrier:∀a∈F,Broad G r a→¬Coupon B₀ β η ε x a B₀) :
    ∃C:Piece V,Prize (stamped p B₀ β η ε) C G B₀ M v₀ v β η ε := by
  have pay:(v₀-v)*(r*r) ≤ M*wages B₀ β η ε x F := by
    rw [Nat.sub_mul]
    omega
  obtain ⟨a,t,q⟩:=p.fat ps rich pay
  obtain ⟨_,_,used,size⟩:=p.width _ t
  have m:4<a.1.length:=Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le width (by rw [Nat.mul_comm d] at size;exact size))
  have two:2≤a.2.length:=by
    have v : a.1 ⊆ a.2.flatMap vertices := by
      intro i n
      obtain ⟨e,r,p⟩:=used i n
      exact List.mem_flatMap.mpr ⟨_,r,vertex_eq.mpr p⟩
    have b:=(p.sisters.raw _ t).gr.nv.length_le_of_subset v
    have eq : (a.2.flatMap vertices).length=a.2.length*4 := by
      rw [all_length]
      exact mass_const a.2 4
    omega
  obtain ⟨_,_,_,g⟩:=fresh (p.sisters.raw _ t) p.sisters.positive two used
  have high:=g.basic_coupon u cap inv ep
  have bound:=(stamp_spec B₀ β η ε x a).1
  refine ⟨a,ps,t,q,rfl,⟨?_,z⟩,(stamp_spec _ _ _ _ _ _).2 3 high,?_⟩
  · intro b _
    have h:=(stamp_spec B₀ β η ε x b).1.1
    change B₀ + stamp_value B₀ β η ε x b ≤ 2*B₀
    omega
  apply Nat.lt_of_le_of_ne bound.1
  intro eq
  rw [eq] at bound
  exact barrier _ t q bound

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.first_award
#print axioms Aperture101.Burst.Meter.Paying.best
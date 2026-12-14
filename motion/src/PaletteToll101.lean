import PalettePurse101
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

/-- The mesh has two spare cells per coordinate.  A parent chosen after
a fixed child side pays these two strips out of one unit of the integer
score, without changing the density constant. -/
def fence (v r:Nat) := (8*(v+1))*r

theorem strip_toll (u:v≤N) (l:0<N) (b:8*N*r≤k) :
    v*((k/r+2)*(k/r+2)*(r*r)) ≤ v*(k*k)+k*k := by
  have j:=Nat.div_mul_le_self k r
  have t:r≤k:=Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<8*N by omega)) b
  have m:(k/r+2)*r≤k+2*r:=by rw [Nat.add_mul];omega
  have r₂:=(Nat.mul_le_mul_left r t)
  have p:=Nat.mul_le_mul_right k
    (Nat.le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 8 u)) b)
  apply Nat.le_trans (m:=v*((k+2*r)*(k+2*r)))
  · rw [show (k/r+2)*(k/r+2)*(r*r)=(k/r+2)*r*((k/r+2)*r) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul m m)
  have z:=Nat.mul_le_mul_left (4*v) r₂
  have f:v*((k+2*r)*(k+2*r))=v*(k*k)+4*v*r*k+4*v*(r*r):=by grind only
  rw [f]
  grind only

theorem mesh_limits (p:0<r) (h:fence v₀ r≤k) (z:n=(k/r+2)*(k/r+2)) :
    k*k≤ n*(r*r) ∧ n*(r*r)≤2*(k*k) ∧
    (v₀+1)*(n*(r*r))≤v₀*(k*k)+2*(k*k) := by
  subst n
  refine ⟨?_,?_,?_⟩
  · have u : k≤(k/r+2)*r := by
      have a:=Nat.lt_mul_div_succ k p
      rw [Nat.mul_comm r,Nat.add_mul] at a
      rw [Nat.add_mul]
      omega
    rw [show (k/r+2)*(k/r+2)*(r*r)=(k/r+2)*r*((k/r+2)*r) by ac_rfl]
    exact Nat.mul_le_mul u u
  · have t:=strip_toll (v:=1) (N:=v₀+1) (by omega) (by omega) h
    omega
  have t:=strip_toll (Nat.le_refl (v₀+1)) (by omega) h
  rw [Nat.add_mul v₀ _ (k*k)] at t
  omega

/-- The factor d simultaneously buys strong splitting and a cutoff of
floor(r/d). We charge the discarded child sheets as one bill. -/
def brick (A H:Nat) := budget A H*budget A H+2*budget A H
def tally (A H:Nat) := 2*brick A H+2

theorem overhead_bound (u:d*k'≤r) :
    overhead A H d k' r ≤ brick A H*(r*r) := by
  unfold overhead brick
  have p:=Nat.mul_le_mul_right (budget A H*r) (Nat.mul_le_mul_left 2 u)
  grind only

theorem cheap (u:d*k'≤r) (h:grid.length*(r*r)≤2*(k*k))
    (s:d*mass grid (cell_scrap l cuts take)≤k*k) :
    penalty l cuts take grid A H d k' r ≤ tally A H*(k*k) := by
  have b:=Nat.mul_le_mul_left grid.length (overhead_bound (A:=A) (H:=H) u)
  have g:=Nat.mul_le_mul_left (brick A H) h
  unfold penalty tally
  grind only

def allowance (j M r:Nat) := ((j+3)*(r*r))/M+1

theorem fee_low (pm:0<M) (b:k*k≤n*(r*r)) :
    (v+3)*(k*k)≤M*(n*allowance v M r) := by
  have a:=Nat.mul_le_mul_left (v+3) b
  have d:=Nat.mul_le_mul_left n (Nat.le_of_lt (Nat.lt_mul_div_succ ((v+3)*(r*r)) pm))
  unfold allowance
  grind only

theorem fee_high (b:n*(r*r)≤2*(k*k)) (c:M≤r*r) :
    M*(n*allowance v M r)≤(2*(v+4))*(k*k) := by
  have a:=Nat.mul_div_le ((v+3)*(r*r)) M
  have d:=Nat.mul_le_mul_left n (show M*allowance v M r≤(v+4)*(r*r) by
    unfold allowance
    grind only)
  have g:=Nat.mul_le_mul_left (v+4) b
  grind only

theorem cap_toll (b:(v₀+1)*(n*(r*r))≤v₀*(k*k)+2*(k*k)) :
    M*(n*chalk v₀ M r)≤v₀*(k*k)+2*(k*k) := by
  unfold chalk
  have a:=Nat.mul_le_mul_left n (Nat.mul_div_le ((v₀+1)*(r*r)) M)
  grind only

theorem balance_toll (pm:0<M) (w:M*W*tally A H≤d)
    (p:cost≤tally A H*(k*k)) (pr:v₀*(k*k)≤M*u+v*(k*k))
    (h₁:k*k≤n*(r*r))
    (h₂:(v₀+1)*(n*(r*r))≤v₀*(k*k)+2*(k*k)) :
    2*d*(n*chalk v₀ M r)+W*cost ≤ 2*d*u+2*d*(n*allowance v M r) := by
  have c:=Nat.mul_le_mul_left (2*d) (cap_toll (M:=M) h₂)
  have k₁:=Nat.mul_le_mul_left (2*d) pr
  have k₂:=Nat.mul_le_mul_left (2*d) (fee_low (v:=v) pm h₁)
  have k₃:=Nat.mul_le_mul_left (M*W) p
  have k₄:=Nat.mul_le_mul_right (k*k) w
  exact Nat.le_of_mul_le_mul_left (c:=M) (by grind only) pm

theorem earn_toll {z gain:Nat}  (pd:0<d) (w:M*W*tally A H≤d)
    (p:cost≤tally A H*(k*k)) (pr:v₀*(k*k)+M*z≤M*u+v*(k*k))
    (cap:M*gain≤(v₀+1)*(r*r))
    (pay:2*d*u≤2*d*(n*gain)+W*cost)
    (h₂:(v₀+1)*(n*(r*r))≤v₀*(k*k)+2*(k*k)) :
    M*z≤(v+3)*(k*k) := by
  have c:=Nat.mul_le_mul_left n cap
  have e:=Nat.mul_le_mul_left (2*d) c
  have h:=Nat.mul_le_mul_left (2*d) h₂
  have k₁:=Nat.mul_le_mul_left (2*d) pr
  have k₂:=Nat.mul_le_mul_left M pay
  have k₃:=Nat.mul_le_mul_left (M*W) p
  have k₄:=Nat.mul_le_mul_right (k*k) w
  exact Nat.le_of_mul_le_mul_left (c:=2*d) (by grind only) (by omega)

/-- A transferable one-rank gain on a substantial parent is impossible.
All siblings and their original charges survive this comparison. -/
theorem Mint.stop {J₀:Nat} {cuts₀:Piece V→Point→List (Piece V)} {take₀:Piece V→Piece V→Prop}
    (p:Mint π A H Q H₀ k i₀ s t x y Z F)
    (pr:0<r) (pk:4≤k') (pp:0<k) (pd:0<d)
    (wid:r≤D*(k'+1)) (lp:J₀≤r) (ip:J₀≤i₀)
    (g:∀a∈F,Districts s a.2 (zone s t x y Z r) x y Z A H d k' r (cuts₀ a))
    (len:grid.length=(k/r+2)*(k/r+2)) (full:fence v₀ r≤k)
    (all:∀a∈F,∀e∈a.2,zone s t x y Z r e∈grid)
    (pay:∀a∈F,value a≤W)
    (base:v₀*(k*k)+M*C.2.length≤M*parent_credit F value Prod.snd+v*(k*k))
    (coin:∀p∈grid,Priceable F value cuts₀ take₀ p B₀ β η ε x)
    (lim:∀{r i s t x y Z F},J₀≤r→J₀≤i→Mint π A H D d r i s t x y Z F→
      M*wages B₀ β η ε x F<(v₀+1)*(r*r))
    (low:d*k'≤r) (bill:d*mass grid (cell_scrap F cuts₀ take₀)≤k*k)
    (rich:M*W*tally A H≤d) (speed:(v+3)*(G*G)<M) (b:Broad G k C) : False := by
  have nz:grid≠[]:=by
    have z:0<grid.length:=by rw [len];exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact List.ne_nil_of_length_pos z
  obtain ⟨q,m,c⟩:=p.sisters.best g pr grid nz all take₀ pay
  have test:=lim lp ip (p.sisters.issue g pr pk q take₀ p.origin wid)
  have cap:=Nat.le_trans (Nat.mul_le_mul_left _ (coin q m).lower) (Nat.le_of_lt test)
  obtain ⟨_,b₁,b₂⟩:=mesh_limits pr full len
  have due:=cheap (A:=A) (H:=H) low b₁ bill
  have h:=earn_toll pd rich due base cap c b₂
  unfold Broad at b
  have j:=Nat.mul_le_mul_left (v+3) b
  have z:0<C.2.length := by
    apply Classical.byContradiction
    intro e
    have u:=Nat.mul_pos pp pp
    rw [show C.2.length=0 by omega,Nat.mul_zero] at b
    omega
  have t:=Nat.mul_lt_mul_of_pos_right speed z
  grind only

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.mesh_limits
#print axioms Aperture101.Burst.Meter.balance_toll
#print axioms Aperture101.Burst.Meter.Mint.stop

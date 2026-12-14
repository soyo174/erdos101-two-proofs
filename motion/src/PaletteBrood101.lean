import PaletteToll101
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

/-- Ledger constants, in the order in which they can be chosen.
G is the reciprocal width of a heavy first sheet, cost and throttle
are independent of M,B and d. Only after all four may one choose d. -/
structure Rates (A H G cost throttle:Nat) : Prop where
  pos : 0<G
  big : 2*(budget A H*budget A H)*(G*G)≤cost
  thin : 8*cost*budget A H*(G*G)≤throttle
  live : 0<cost
  use : 0<throttle

theorem choose_rates (A H G:Nat) (p:0<G) :
    ∃cost throttle:Nat,G≤throttle ∧ Rates A H G cost throttle := by
  let cost:=2*(budget A H*budget A H)*(G*G)+1
  let t:=8*cost*budget A H*(G*G)+G
  exact ⟨cost,t, Nat.le_add_left _ _, p, Nat.le_succ _,Nat.le_add_right _ _,
    Nat.succ_pos _,Nat.lt_of_lt_of_le p (Nat.le_add_left _ _)⟩

def tariff (A H G cost throttle v:Nat) :=
  16*cost*(budget A H*budget A H)*(v+4)*(throttle*throttle)*(G*G)

theorem Rates.big_bill (u:Rates A H G cost throttle) (e:G*G*tally A H≤d)
    (a:m≤budget A H*k) (b:k*k≤G*G*n) (s:gross≤tally A H*(k*k)) :
    2*d*(m*m)+cost*gross≤cost*(2*d*n) := by
  have g:=Nat.mul_le_mul a a
  have l:=Nat.mul_le_mul_left (2*d) g
  have p:=Nat.mul_le_mul_left (2*d*(budget A H*budget A H)) b
  have q:=Nat.mul_le_mul_right (d*n) u.big
  have r:=Nat.mul_le_mul_right (cost*n) e
  have t:=Nat.mul_le_mul_left (cost*tally A H) b
  have j:=Nat.mul_le_mul_left cost s
  grind only

theorem Rates.thin_bill (u:Rates A H G cost throttle) (a:k≤G*m)
    (b:n*(r*r)≤2*(k*k)) :
    4*cost*(n*(r*(budget A H*r))) ≤ throttle*(m*m) := by
  have p:=Nat.mul_le_mul_left (4*cost*budget A H) b
  have q:=Nat.mul_le_mul_left (8*cost*budget A H) (Nat.mul_le_mul a a)
  have j:=Nat.mul_le_mul_right (m*m) u.thin
  grind only

def bounty (t r:Nat) := r*r/(t*t)

theorem enough_bounty (p:0<throttle) (h:throttle≤r) :
    0<bounty throttle r ∧ throttle*throttle*bounty throttle r≤r*r ∧
    r*r≤2* (throttle*throttle)*bounty throttle r := by
  have f:=Nat.mul_pos p p
  have m:=Nat.div_pos (Nat.mul_le_mul h h) f
  unfold bounty
  refine ⟨m,Nat.mul_div_le _ _,?_⟩
  have t:=Nat.lt_mul_div_succ (r*r) f
  have u:=Nat.mul_le_mul_left (throttle*throttle) (show r*r/(throttle*throttle)+1≤
    2*(r*r/(throttle*throttle)) by
      generalize r*r/(throttle*throttle)=z at m ⊢;omega)
  exact Nat.le_trans (Nat.le_of_lt t) (by rw [Nat.mul_left_comm] at u; rw [Nat.mul_assoc 2]; exact u)

theorem Rates.rare_bill (u:Rates A H G cost throttle) (a:k≤G*m)
    (b:n*(r*r)≤2*(k*k)) (c:M≤r*r) (mp:0<M) (w:throttle≤r)
    (v₁:tariff A H G cost throttle v≤M) :
    4*cost*(((budget A H*r)*(budget A H*r))*(n*allowance v M r)) ≤
      bounty throttle r*(m*m) := by
  have h:= (enough_bounty u.use w).2.2
  have z:=fee_high (v:=v) b c
  have q:=Nat.mul_le_mul_left (4*cost*(budget A H*budget A H)*(r*r)) z
  have f:=Nat.mul_le_mul_left (8*cost*(budget A H*budget A H)*(v+4)*(k*k)) h
  have g:=Nat.mul_le_mul_left
    (16*cost*(budget A H*budget A H)*(v+4)*(throttle*throttle)*bounty throttle r)
    (Nat.mul_le_mul a a)
  have l:=Nat.mul_le_mul_right (bounty throttle r*(m*m)) v₁
  unfold tariff at l
  exact Nat.le_of_mul_le_mul_left (c:=M) (by grind only) mp

/-- A genuine original sheet family and its paid prices, kept even
when only one of the sheets will be read out. -/
structure Runway (π:Motion.Beacon.Sample V K) (A H Q H₀:Nat) where
  side : Nat
  slot : Nat
  s : List V
  t : List (Quad V)
  x : V→K
  y : V→K
  Z : Quad V→K×K
  F : List (Piece V)
  value : Piece V→Nat
  paid : Mint π A H Q H₀ side slot s t x y Z F

variable {w₀:Runway π A H Q H₀}

def Runway.credit (w:Runway π A H Q H₀) :=
  parent_credit w.F w.value Prod.snd

structure Settled (w:Runway π A H Q H₀) (W M v₀ v:Nat) : Prop where
  cap : ∀a∈w.F,w.value a≤W
  score : v₀*(w.side*w.side)≤M*w.credit+v*(w.side*w.side)

structure Paying (w:Runway π A H Q H₀) (d r:Nat) where
  grid : List Point
  cuts : Piece V→Point→List (Piece V)
  take : Piece V→Piece V→Prop
  ok : grid.Nodup
  len : grid.length=(w.side/r+2)*(w.side/r+2)
  cover : ∀a∈w.F,∀e∈a.2,zone w.s w.t w.x w.y w.Z r e∈grid
  district : ∀a∈w.F,Districts w.s a.2 (zone w.s w.t w.x w.y w.Z r)
    w.x w.y w.Z A H d (r/d) r (cuts a)

variable {u₀:Paying w₀ d r}

def Paying.cut (u:Paying w₀ d r) (C:Piece V) (throttle v₀ M:Nat) :=
  highest u.grid (u.cuts C) (u.take C) (cell_credit w₀.F w₀.value u.cuts u.take)
    (chalk v₀ M r) (bounty throttle r) r throttle

def Paying.ready (u:Paying w₀ d r) (B:Nat) (β η ε:K) :=
  ∀p∈u.grid,Priceable w₀.F w₀.value u.cuts u.take p B β η ε w₀.x

def Paying.frugal (u:Paying w₀ d r) :=
  d*mass u.grid (cell_scrap w₀.F u.cuts u.take)≤w₀.side*w₀.side

def Runway.place (w:Runway π A H Q H₀) (C:Piece V) (p:Piece V→Prop) :
    Ridgeway V K := ⟨C.1,C.2,w.x,w.y,w.Z,p⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Paying.bill (u:Paying w₀ d r) (ok:u.frugal) (pr:0<r)
    (full:fence v₀ r≤w₀.side) :
    penalty w₀.F u.cuts u.take u.grid A H d (r/d) r ≤ tally A H*(w₀.side*w₀.side) :=
  cheap (Nat.mul_div_le _ _) (mesh_limits pr full u.len).2.1 ok

theorem Paying.qualified (u:Paying w₀ d r) (pd:0<d) (pr:0<r) (pk:4≤r/d) {b:Piece V}
    (m:u.ready B₀ β η ε) (c:C∈w₀.F) (pay:w₀.value C≤B₀+n)
    (h:u.cut C throttle v₀ M b)
    (pm:0<M) (pt:0<throttle) (tr:throttle≤r) (n₁:N≤r) (n₂:N≤w₀.slot) :
    Contender π A H B₀ M v₀ d d n β η w₀.x b N ε :=
  w₀.paid.sisters.contender u.district pr pk w₀.paid.origin
    (Nat.le_of_lt (Nat.lt_mul_div_succ _ pd)) n₁ n₂ m c pay h pm pt
    (enough_bounty pt tr).2.1

theorem Paying.park (u:Paying w₀ d r) (c:C∈w₀.F) (wide:Broad G w₀.side C)
    (ps:0<w₀.side) (pr:0<r) (pd:0<d) (pk:4≤r/d)
    (m:Settled w₀ W M v₀ v) (h:u.ready B₀ β η ε) (j:u.frugal)
    (costs:Rates A H G cost throttle)
    (d₁:G*G*tally A H≤d) (d₂:M*W*tally A H≤d)
    (m₁:0<M) (m₂:tariff A H G cost throttle v≤M)
    (r₁:M≤r*r) (r₂:throttle≤r) (full:fence v₀ r≤w₀.side)
    (b:G≤D) (bd:throttle*throttle≤D ∧ 2*cost≤D)
    (s₁:N≤C.1.length) (s₂:N≤w₀.slot)
    (e₁:J₁≤r) (e₂:J₁≤w₀.slot)
    (lim:∀{r i s t x y Z F},J₁≤r→J₁≤i→Mint π A H d d r i s t x y Z F→
      M*wages B₀ β η ε x F<(v₀+1)*(r*r)) :
    Parked π A H D d r N (w₀.place C (u.cut C throttle v₀ M)) := by
  have c₁:=w₀.paid.measure c wide
  have a:=Nat.le_trans c₁.1 (Nat.mul_le_mul_right _ b)
  have span:Spread w₀.s w₀.t w₀.x w₀.y w₀.Z w₀.F Prod.snd (D*C.1.length) :=
    fun e h f g=>Array101.Palette.Scale.Tile.Near.mono a (w₀.paid.diameter e h f g)
  have roll: C.1.length≤budget A H*w₀.side:=Nat.le_trans
    ((w₀.paid.sisters.raw _ c).gr.nv.length_le_of_subset
      (fun _ m=>List.mem_flatMap.mpr ⟨C,c,m⟩)) w₀.paid.quota
  have pos:C.2≠[]:=by
    intro n
    have t:=Nat.mul_pos ps ps
    unfold Broad at wide
    rw [n,List.length_nil,Nat.mul_zero] at wide
    omega
  obtain ⟨k₁,k₂,k₃⟩:=mesh_limits pr full u.len
  have j₁:=u.bill j pr full
  exact w₀.paid.sisters.high pr pd c (w₀.paid.width _ c).1 pos span u.district u.cover
    u.ok ⟨(enough_bounty costs.use r₂).1,costs.use⟩ m.cap
    (balance_toll m₁ d₂ j₁ m.score k₁ k₃)
    (costs.big_bill d₁ roll wide j₁) (costs.thin_bill c₁.1 k₂)
    (costs.rare_bill c₁.1 k₂ r₁ m₁ r₂ m₂) bd
    (fun p t=>(h p t).ceiling m₁ (lim e₁ e₂ (w₀.paid.sisters.issue u.district pr pk p u.take
      w₀.paid.origin (Nat.le_of_lt (Nat.lt_mul_div_succ _ pd))))) ⟨_,s₂,w₀.paid.origin⟩ s₁

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Rates.rare_bill
#print axioms Aperture101.Burst.Meter.Paying.qualified
#print axioms Aperture101.Burst.Meter.Paying.park
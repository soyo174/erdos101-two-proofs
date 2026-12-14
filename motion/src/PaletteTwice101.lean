import PaletteRate101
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

/-- Test the gap at half the linear scale of the width test. A
subsequent one-rank challenge still has room for rounding errors. -/
def Paying.strict (u:Paying w₀ d r) (C:Piece V) (throttle v₀ M:Nat) :=
  highest u.grid (u.cuts C) (u.take C) (cell_credit w₀.F w₀.value u.cuts u.take)
    (chalk v₀ M r) (bounty (2*throttle) r) r throttle

theorem Rates.twice (p:Rates A H G cost throttle) :
    Rates A H G cost (2*throttle) :=
  ⟨p.pos,p.big,Nat.le_trans p.thin (by omega),p.live,Nat.lt_of_lt_of_le p.use (by omega)⟩

theorem Paying.park_strict (u:Paying w₀ d r) (c:C∈w₀.F) (wide:Broad G w₀.side C)
    (ps:0<w₀.side) (pr:0<r) (pd:0<d) (pk:4≤r/d)
    (m:Settled w₀ W M v₀ v) (h:u.ready B₀ β η ε) (j:u.frugal)
    (costs:Rates A H G cost throttle)
    (d₁:G*G*tally A H≤d) (d₂:M*W*tally A H≤d)
    (m₁:0<M) (m₂:tariff A H G cost (2*throttle) v≤M)
    (r₁:M≤r*r) (r₂:2*throttle≤r) (full:fence v₀ r≤w₀.side)
    (b:G≤D) (bd:throttle*throttle≤D ∧ 2*cost≤D)
    (s₁:N≤C.1.length) (s₂:N≤w₀.slot)
    (e₁:J₁≤r) (e₂:J₁≤w₀.slot)
    (lim:∀{r i s t x y Z F},J₁≤r→J₁≤i→Mint π A H d d r i s t x y Z F→
      M*wages B₀ β η ε x F<(v₀+1)*(r*r)) :
    Parked π A H D d r N (w₀.place C (u.strict C throttle v₀ M)) := by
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
    u.ok ⟨(enough_bounty costs.twice.use r₂).1,costs.use⟩ m.cap
    (balance_toll m₁ d₂ j₁ m.score k₁ k₃)
    (costs.big_bill d₁ roll wide j₁) (costs.thin_bill c₁.1 k₂)
    (costs.twice.rare_bill c₁.1 k₂ r₁ m₁ r₂ m₂) bd
    (fun p t=>(h p t).ceiling m₁ (lim e₁ e₂ (w₀.paid.sisters.issue u.district pr pk p u.take
      w₀.paid.origin (Nat.le_of_lt (Nat.lt_mul_div_succ _ pd))))) ⟨_,s₂,w₀.paid.origin⟩ s₁


theorem Policy.hot (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (j:Prize w₀ C G B₀ M v₀ 2 β₀ η₀ ε₀)
    (u:Paying w₀ d r) (pd:0<d) (pr:0<r) (pk:4≤r/d)
    (ready:u.ready B₀ β η ε) (h:u.strict C throttle v₀ M c')
    (lim:∀p∈u.grid,M*wages B₀ β η ε w₀.x (Runway.slot_child u p) < (v₀+1)*(r*r)) :
    ∃w':Runway π A H d d,w'.side=r ∧ w'.slot=w₀.slot ∧ w'.x=w₀.x ∧ w'.y=w₀.y ∧ w'.Z=w₀.Z ∧
      Prize w' c' throttle B₀ M v₀ Δ β η ε ∧
      stamp_value B₀ β η ε w'.x c'=stamp_value B₀ β₀ η₀ ε₀ w₀.x C := by
  let q:=choose h.2.2
  obtain ⟨mem,atq,ceil⟩:=choose_spec h.2.2
  have cash:=u.live pd pr pk q
  have pc:=ready q mem
  have use:c'∈open_at q u.cuts u.take C:=Aperture101.Net.mem.mpr ⟨atq,h.1⟩
  let w':=stamped cash B₀ β η ε
  have in_child:c'∈w'.F:= List.mem_flatMap.mpr ⟨C,j.member,use⟩
  have cut:(v₀+1)*(r*r) ≤ M*(cell_credit w₀.F w₀.value u.cuts u.take q+bounty (2*throttle) r):=by
    have lt:chalk v₀ M r < cell_credit w₀.F w₀.value u.cuts u.take q+bounty (2*throttle) r := by
      change debt _ _ q < _ at ceil
      unfold debt at ceil
      omega
    rw [Nat.mul_comm M]
    exact Nat.le_of_lt (Nat.lt_mul_of_div_lt lt p.reserve.amount)
  have inc:=Nat.mul_le_mul_left M pc.lower
  have k:M*bounty (2*throttle) r≤Δ*(r*r):=by
    rw [p.set,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have cost:v₀*(r*r)≤M*w'.credit+Δ*(r*r):=by
    change v₀*(r*r)≤ M*wages B₀ β η ε w₀.x (Runway.slot_child u q)+_
    unfold Runway.slot_child
    rw [Nat.mul_add,Nat.add_mul] at cut
    omega
  have eq:stamp_value B₀ β η ε w₀.x c' = stamp_value B₀ β₀ η₀ ε₀ w₀.x C := by
    suffices ex:worth B₀ β η ε w₀.x c'=w₀.value C by
      rw [j.priced] at ex
      exact Nat.add_left_cancel ex
    apply Nat.le_antisymm _ (pc _ j.member _ use)
    apply Nat.le_of_not_lt
    intro lt
    have extra:=pc.bonus j.member use lt
    have step: (2*throttle)*(2*throttle)*bounty (2*throttle) r ≤ r*r := Nat.mul_div_le _ _
    have rise: bounty (2*throttle) r ≤ c'.2.length:=by
      apply Nat.le_of_mul_le_mul_left (c:=(2*throttle)*(2*throttle)) _ 
        (Nat.mul_pos p.base.twice.use p.base.twice.use)
      apply Nat.le_trans step
      apply Nat.le_trans h.2.1
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    exact Nat.not_le_of_gt (lim _ mem) (Nat.le_trans cut (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.add_le_add_left rise _) extra)))
  refine ⟨w',rfl,rfl,rfl,rfl,rfl,⟨pr,in_child,h.2.1,rfl,⟨?_,cost⟩,?_,?_⟩,eq⟩
  · intro a _
    have cap:=(stamp_spec B₀ β η ε w₀.x a).1.1
    change B₀+stamp_value B₀ β η ε w₀.x a ≤ 2*B₀
    omega
  · exact Nat.le_trans j.lo (Nat.le_of_eq eq.symm)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) j.hi

def theater (G cost T:Nat):=G+T*T+2*cost

theorem Policy.second_pick (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (pd:0<d) (bp:0<β) (ep:0<η)
    (d₁:G*G*tally A H≤d) (d₂:M*(2*B₀)*tally A H≤d) :
    ∃N:Nat,0<N ∧ ∃ξ:K,0<ξ ∧
    ∀{Q H₀ r:Nat} {w:Runway π A H Q H₀} {C:Piece V}
      (u:Paying w d r) {ε β₀ η₀ ε₀:K},
      N≤r→4*d<r→0<ε→ε≤ξ→fence v₀ r≤w.side→N≤w.slot→
      Prize w C G B₀ M v₀ 2 β₀ η₀ ε₀→u.ready B₀ β η ε→u.frugal→
      let hot:=u.strict C throttle v₀ M
      (∀n:Nat,n≤C.1.length→n≤w.slot→
        Parked π A H (theater G cost throttle) d r n (w.place C hot)) ∧
      ∀b:Piece V,hot b→
        ∃w':Runway π A H d d,w'.side=r ∧ w'.slot=w.slot ∧ w'.x=w.x ∧ w'.y=w.y ∧ w'.Z=w.Z ∧
        Prize w' b throttle B₀ M v₀ Δ β η ε ∧
        stamp_value B₀ β η ε w'.x b=stamp_value B₀ β₀ η₀ ε₀ w.x C := by
  obtain ⟨J,ξ,pξ,h⟩:=p.reserve.limit d d β η pd pd bp ep
  refine ⟨J+M+2*throttle+1,Nat.succ_pos _,_,pξ,?_⟩
  intro Q H₀ r w C u ε β₀ η₀ ε₀ nr big _ hε span index pr ready frugal
  have size:0<r:=by omega
  have pk:4≤r/d:=(Nat.le_div_iff_mul_le pd).mpr (by omega)
  have lim : ∀{r i s t x y Z F},J≤r→J≤i→Mint π A H d d r i s t x y Z F→
      M*wages B₀ β η ε x F<(v₀+1)*(r*r) := by
    intro r i s t x y Z F a b c
    apply Nat.lt_of_le_of_lt _ (h a b c)
    apply Nat.mul_le_mul_left
    apply mass_mono
    intro i _
    exact Nat.mul_le_mul_right _ (worth.mono x _ B₀ (Std.le_refl _) (Std.le_refl _) hε)
  constructor
  · intro n l k
    apply u.park_strict pr.member pr.weight pr.side size pd pk pr.score ready frugal p.base
      d₁ d₂ p.reserve.amount p.fee (Nat.le_trans (by omega : M≤r)
      (Nat.le_mul_of_pos_right _ size)) (by omega) span _ _ l k (by omega) (by omega) lim
    · unfold theater; omega
    unfold theater; omega
  intro b z
  exact p.hot pr u pd size pk ready z (fun a _=>lim (by omega) (by omega) (u.live pd size pk a))

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Paying.park_strict
#print axioms Aperture101.Burst.Meter.Policy.hot
#print axioms Aperture101.Burst.Meter.Policy.second_pick
import PaletteStep101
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

/-- First- and second-stage budgets. The clipping threshold depends on
the weaker width threshold T of a hot second child; the margin at stage
one is computed against the original G, not T. -/
structure Policy (π:Motion.Beacon.Sample V K) (A H G cost T B M v₀ Δ:Nat) : Prop where
  reserve : Purse π A H T B M v₀
  first : M*(2*B)*budget A H<G*(v₀-2)
  base : Rates A H G cost T
  later : G≤T
  fee : tariff A H G cost (2*T) 2≤M
  boost : (Δ+3)*(T*T)<M
  set : M=Δ*((2*T)*(2*T))
  pos : 2≤Δ

theorem rate_plan (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (p:Dense (A:K) D π) (a:0<A) (b:0<D) :
    ∃G cost T B M v₀ Δ:Nat,Policy π A (16*D) G cost T B M v₀ Δ := by
  let H:=16*D
  let G:=4*(2*D)*budget A H+1
  have pos:0<G:=Nat.succ_pos _
  obtain ⟨cost,T,later,base⟩:=choose_rates A H G pos
  have s:4*D*budget A (16*D)<T:=by
    apply Nat.lt_of_lt_of_le _ later
    unfold G H
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨B,hB,z⟩:=open_purse law cg bar cp p a b s
  let K₀:=16*cost*(budget A H*budget A H)*(2+4)*(G*G)+1
  let Δ:Nat:=2*D*K₀
  let m₀:=K₀*((2*T)*(2*T))
  let M:=2*D*m₀
  have tpos:=base.use
  have k₁:0<K₀:=Nat.succ_pos _
  have d₁:2≤Δ:=Nat.le_trans (by omega : 2≤2*D) (Nat.le_mul_of_pos_right _ k₁)
  have w:=Nat.mul_pos (show 0<2*T by omega) (show 0<2*T by omega)
  have u:0<m₀:=Nat.mul_pos k₁ w
  obtain ⟨v₀,paid,res⟩:=z m₀ u
  have k₂:4≤v₀:=Nat.le_trans (by omega : 4≤B)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ u) paid)
  have h:M=Δ*((2*T)*(2*T)):= (Nat.mul_assoc _ _ _).symm
  refine ⟨G,cost,T,B,M,v₀,Δ,res,?_,base,later,?_,?_,h,d₁⟩
  · apply launch_margin (D:=2*D) res.amount (by omega) (Nat.lt_succ_self _)
    have p₁:=Nat.mul_le_mul_left (2*D) paid
    have p₂:=Nat.mul_le_mul_left (2*D) (show v₀≤2*(v₀-2) by omega)
    grind only
  · rw [h]
    unfold tariff
    rw [Nat.mul_right_comm _ _ (G*G)]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left K₀ (by omega))
  rw [h]
  have e:=Nat.mul_lt_mul_of_pos_right (show Δ+3<4*Δ by omega) (Nat.mul_pos tpos tpos)
  grind only

theorem Policy.first_pick (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (pd:0<d) (cap:(A:K)+1≤β) (ep:0<η) (inv:ballotBox (A:K) η≤1) :
    ∃N:Nat,0<N ∧ ∃ξ:K,0<ξ ∧
      ∀{Q H₀ r:Nat} {w:Runway π A H Q H₀} (u:Paying w d r) {ε:K},
      N≤r→4*d<r→0<ε→ε≤ξ→Settled w (2*B₀) M v₀ 0→u.ready B₀ β η ε→u.frugal→
      M*(2*B₀)*tally A H≤d→fence v₀ r≤w.side→
      ∃w':Runway π A H d d,∃C:Piece V,w'.side=r ∧ w'.slot=w.slot ∧
      Prize w' C G B₀ M v₀ 2 β η ε := by
  obtain ⟨N,a,ξ,b,c⟩:=p.reserve.bound.safe (π:=π) pd ep p.reserve.side
  refine ⟨_,a,_,b,?_⟩
  intro Q H₀ r w u ε nr big pe le z h j fee full
  have pr:=Nat.lt_of_lt_of_le a nr
  obtain ⟨q,_,e⟩:=u.best pr pd z h j fee full
  have live:=u.live pd pr (by
    rw [Nat.le_div_iff_mul_le pd]
    omega) q
  obtain ⟨C,t⟩:=first_award live pr p.first e (Nat.le_of_lt p.reserve.positive) cap inv pe
    big (fun i n wide coupon=>c nr live n (Nat.le_trans wide (Nat.mul_le_mul_right _
      (Nat.mul_le_mul p.later p.later))) (coupon.mono (Std.le_refl _) (Std.le_refl _) le))
  exact ⟨_,C,rfl,rfl,t⟩

theorem Prize.contender (j:Prize w₀ C G B₀ M v₀ v β η ε)
    (margin:(v+1)*(G*G)≤M)
    (eq:stamp_value B₀ β η ε w₀.x C=m)
    (n:N≤w₀.side) (n':N≤w₀.slot) (sm:ε≤δ) :
    Contender π A H B₀ M v₀ Q H₀ m β η w₀.x C N δ := by
  refine ⟨_,_,_,_,_,_,_,n,n',w₀.paid,?_⟩
  intro γ η₁ h e a
  have f:∀i∈w₀.F,w₀.value i≤worth B₀ γ η₁ δ w₀.x i := by
    rw [j.priced]
    exact fun i _=>worth.mono _ _ _ h e sm
  have u:w₀.value C+1≤worth B₀ γ η₁ δ w₀.x C:=by
    rw [j.priced]
    unfold worth
    rw [eq,Nat.add_assoc]
    exact Nat.add_le_add_left ((stamp_spec _ _ _ _ _ _).2 _ a) _
  have b:w₀.credit + C.2.length≤wages B₀ γ η₁ δ w₀.x w₀.F:=by
    apply mass_bonus (fun i l=>Nat.mul_le_mul_right _ (f i l)) j.member
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right C.2.length u
  have c:=Nat.mul_le_mul_left M b
  have s:=j.score.score
  have w:=Nat.mul_le_mul_left (v+1) j.weight
  have q:=Nat.mul_le_mul_right C.2.length margin
  grind only

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Policy.slack (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (f:v≤Δ) (l:G₀≤throttle) :
    (v+1)*(G₀*G₀)≤M :=
  Nat.le_trans (Nat.mul_le_mul (by omega : v+1≤Δ+3) (Nat.mul_le_mul l l))
    (Nat.le_of_lt p.boost)

def Winning (π:Motion.Beacon.Sample V K) (A H G B M v₀ Q d m v:Nat) (β η:K)
    (α:Ultra) (XX:Nat→V→K) (c₀:Nat→Piece V) :=
  ∀N:Nat,∀ε:K,0<ε→α.p (fun n=>∃w:Runway π A H Q d,∃δ:K,
     N≤w.side ∧ N≤w.slot ∧ w.x=XX n ∧ 0<δ ∧ δ≤ε ∧
     Prize w (c₀ n) G B M v₀ v β η δ ∧ stamp_value B β η δ w.x (c₀ n)=m)

theorem Winning.press (h:Winning π A H G B₀ M v₀ Q d m v β η α XX c₀)
    (lid:Lid π A H B₀ M v₀) (margin:(v+1)*(G*G)≤M)
    (a:0<Q) (b:0<d) (c:0<β) (e:0<η) :
    Pressure π α XX c₀ m := by
  obtain ⟨_,_,_,_,_,_,_,_,p,eq⟩:=Ultra.exists_at (h 0 1 (by grind only))
  refine ⟨A,H,B₀,M,v₀,Q,d,β,η,a,b,c,e,eq ▸ p.hi,lid,?_⟩
  intro N ε pe
  apply α.more (h N ε pe)
  rintro n ⟨w,δ,s,t,r,_,u,v,z⟩
  rw [←r]
  exact v.contender margin z s t u

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.rate_plan
#print axioms Aperture101.Burst.Meter.Policy.first_pick
#print axioms Aperture101.Burst.Meter.Winning.press
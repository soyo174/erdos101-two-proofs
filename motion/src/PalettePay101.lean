import PaletteBrace101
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

def Growing (α:Ultra) (ws:Nat→Runway π A H Q H₀) :=
  ∀n:Nat, α.p (fun i=>n≤(ws i).side ∧ n≤(ws i).slot)

def Issued (α:Ultra) (ws:Nat→Runway π A H Q H₀) (B:Nat) (β η:K) :=
  ∀ε:K,0<ε→α.p (fun i=>∃δ:K,0<δ ∧ δ≤ε ∧ (ws i).certified B β η δ)

def Exchange (α:Ultra) (ws:Nat→Runway π A H Q H₀) (d B:Nat)
    (bid:Nat→Piece V→Nat) (duty:K→Nat→Piece V→Piece V→Prop) :=
  ∃β η γ:K,0<β ∧ 0<η ∧ 0<γ ∧ ∃N:Nat,∀r:Nat,N≤r→∀ε:K,0<ε→
    α.p (fun n=>∃u:Paying (ws n) d r,
      u.frugal ∧ (∀p∈u.grid,Priceable (ws n).F (bid n) u.cuts u.take p B β η ε (ws n).x) ∧
      ∀a∈(ws n).F,∀b,u.take a b→duty γ n a b)

def ordinary (ws:Nat→Runway π A H Q H₀) (i:Nat) := (ws i).value

def FlatFee (V K:Type) (_:K) (_:Nat) (_ _:Piece V):Prop:=True

def Standard (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ B:Nat} {β η:K}
   {α:Ultra} {ws:Nat→Runway π A H Q H₀},
    0<Q→0<H₀→0<β→0<η→Growing α ws→Issued α ws B β η→
    (∀n,(ws n).F.flatMap Prod.snd≠[])→
    ∀d:Nat,0<d→Exchange α ws d B (ordinary ws) (FlatFee V K)

theorem Purse.start (p:Purse π A H G B₀ M v₀) (cp:Supremum K)
    (α:Ultra) :
    ∃Q H₀:Nat,∃β η:K,0<Q ∧ 0<H₀ ∧ 0<β ∧ 0<η ∧
    ∃ws:Nat→Runway π A H Q H₀,Growing α ws ∧ Issued α ws B₀ β η ∧
    (∀n,(ws n).F.flatMap Prod.snd≠[]) ∧ ∀n,Settled (ws n) (2*B₀) M v₀ 0 := by
  obtain ⟨Q,H₀,β,η,a,b,c,e,o⟩:=p.roster
  have one (n:Nat):∃w:Runway π A H Q H₀,
      (n≤w.side ∧ n≤w.slot) ∧ (∃δ:K,0<δ ∧ δ≤tiny K n ∧ w.certified B₀ β η δ) ∧
      w.F.flatMap Prod.snd≠[] ∧ Settled w (2*B₀) M v₀ 0 := by
    obtain ⟨k,i,δ,s,t,x,y,Z,F,sk,sp,si,dp,le,q,h,⟨C,l,z⟩,_⟩:=o n _ (tiny_pos K n)
    refine ⟨stamped q B₀ β η δ,⟨sk,si⟩,⟨δ,dp,le,rfl⟩,?_,⟨?_,?_⟩⟩
    · have nz:0<C.2.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos sp sp) z)
      obtain ⟨v,j⟩:=List.exists_mem_of_ne_nil C.2 (List.ne_nil_of_length_pos nz)
      exact List.ne_nil_of_mem (a:=v) (List.mem_flatMap.mpr ⟨C,l,j⟩)
    · intro a _
      have hi:=(stamp_spec B₀ β η δ x a).1.1
      change B₀+stamp_value B₀ β η δ x a≤2*B₀
      omega
    exact Nat.le_trans h (Nat.le_add_right _ _)
  obtain ⟨ws,x⟩:=Classical.axiomOfChoice one
  refine ⟨Q,H₀,β,η,a,b,c,e,ws,?_,?_,fun n=>(x n).2.2.1,fun n=>(x n).2.2.2⟩
  · intro i
    exact α.tails ⟨i,fun n t=>⟨Nat.le_trans t (x n).1.1,Nat.le_trans t (x n).1.2⟩⟩
  intro ε h
  apply α.more (tiny_follows cp ε h)
  intro n q
  obtain ⟨δ,l,m,t⟩:=(x n).2.1
  exact ⟨δ,l,Std.le_trans m (by have:=q.2;grind only),t⟩

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem fit_margin (ε δ:K) (p:0<ε) (q:0<δ) :
    ∃ξ:K,0<ξ ∧ ξ≤ε ∧ ξ≤δ:=by
  rcases Std.le_total (a:=ε) (b:=δ) with h|h
  · exact ⟨_,p,Std.le_refl _,h⟩
  exact ⟨_,q,h,Std.le_refl _⟩

theorem Policy.start (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (cp:Supremum K) (h:Standard V K) :
    ∃d:Nat,∃β η:K,0<d ∧ 0<β ∧ 0<η ∧ (A:K)+1≤β ∧
      Rich π A H d G B₀ M v₀ β η := by
  let α:=Germ.free
  obtain ⟨Q,H₀,_,_,a,b,c,e,ws,g,i,l,y⟩:=p.reserve.start cp α
  let d:=M*(2*B₀)*tally A H+1
  have dp:0<d:=Nat.succ_pos _
  obtain ⟨β₀,η₀,_,_,ep,_,S,apply_grid⟩:=h a b c e g i l d dp
  obtain ⟨β,η,bl,pη,ge,sm,cap,inv⟩:=raise_limits A η₀ β₀ ep
  obtain ⟨L,_,ξ,lξ,pick⟩:=p.first_pick dp cap pη inv
  refine ⟨d,β,η,dp,bl,pη,cap,?_⟩
  intro N
  let r:=N+L+S+4*d+1
  refine ⟨r,by unfold r;omega,?_⟩
  intro n ε pε
  obtain ⟨δ,pt,lt,wt⟩:=fit_margin ε ξ pε lξ
  obtain ⟨j,⟨u,f,m,_⟩,x,z⟩:=Ultra.exists_at (α.both
    (apply_grid r (by unfold r;omega) δ pt) (g (n+fence v₀ r)))
  have q:u.ready B₀ β η δ:=fun s b=>(m s b).mono ge sm (Std.le_refl _)
  obtain ⟨w,C,v,b,h⟩:=pick u (by unfold r;omega) (by unfold r;omega) pt wt (y j) q f
    (Nat.le_succ _) (by omega)
  exact ⟨w,C,δ,v,by omega,pt,lt,h⟩

/-- A chosen sheet may require a one-unit bonus, in addition to
payment of the published prices on every other sheet. -/
def raised (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V) (n:Nat) (a:Piece V) :=
  (ws n).value a + if a=c n then 1 else 0

def Gallery (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V)
    (G B M v₀ v m:Nat) (β η:K) :=
  Growing α ws ∧ ∀n,∃δ:K,0<δ ∧ δ≤tiny K n ∧
    Prize (ws n) (c n) G B M v₀ v β η δ ∧ stamp_value B β η δ (ws n).x (c n)=m

theorem Gallery.issued (h:Gallery α ws c₀ G B₀ M v₀ v m β η) (cp:Supremum K) :
    Issued α ws B₀ β η := by
  intro ε pe
  apply α.more (tiny_follows cp ε pe)
  intro n q
  obtain ⟨δ,a,b,p,_⟩:=h.2 n
  exact ⟨δ,a,Std.le_trans b (by have:=q.2;grind only),p.priced⟩

theorem Gallery.winning (h:Gallery α ws c₀ G B₀ M v₀ v m β η) (cp:Supremum K) :
    Winning π A H G B₀ M v₀ Q H₀ m v β η α (fun n=>(ws n).x) c₀ := by
  intro n ε pe
  apply α.more (α.both (h.1 n) (tiny_follows cp ε pe))
  rintro j ⟨⟨a,b⟩,q⟩
  obtain ⟨δ,r,l,t,z⟩:=h.2 j
  exact ⟨_,_,a,b,rfl,r,Std.le_trans l (by have:=q.2;grind only),t,z⟩

theorem Gallery.reject (h:Gallery α ws c₀ G B₀ M v₀ v m β η)
    (lid:Lid π A H B₀ M v₀)
    (pv:(v+3)*(G*G)<M)
    (f:∀d:Nat,0<d→Exchange α ws d B₀ (raised ws c₀) (FlatFee V K)) : False := by
  let d:=M*(2*B₀+1)*tally A H+1
  have pd:0<d:=Nat.succ_pos _
  obtain ⟨b,e,_,l,k,_,a,y⟩:=f d pd
  obtain ⟨J,ε,p,lim⟩:=lid d d b e pd pd l k
  let r:=a+J+4*d+1
  have pr:0<r:=Nat.succ_pos _
  have kr:4≤r/d:=(Nat.le_div_iff_mul_le pd).mpr (by unfold r;omega)
  obtain ⟨n,⟨u,fr,coin,_⟩,o,q⟩:=Ultra.exists_at
    (α.both (y r (by unfold r;omega) _ p) (h.1 (fence v₀ r + J)))
  obtain ⟨_,_,_,z,_⟩:=h.2 n
  have bound:∀i∈(ws n).F,raised ws c₀ n i≤2*B₀+1:=by
    intro i j
    have mem:=z.score.cap _ j
    unfold raised
    split <;>omega
  have jump:(ws n).credit+(c₀ n).2.length ≤ parent_credit (ws n).F (raised ws c₀ n) Prod.snd:=by
    apply mass_bonus _ z.member
    · simp [raised,Nat.add_mul]
    intro i _
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have bill:v₀*((ws n).side*(ws n).side)+M*(c₀ n).2.length≤
      M*parent_credit (ws n).F (raised ws c₀ n) Prod.snd+v*((ws n).side*(ws n).side):=by
    have e:=Nat.mul_le_mul_left M jump
    rw [Nat.mul_add] at e
    have score:=z.score.score
    omega
  exact (ws n).paid.stop pr kr z.side pd (D:=d) (G:=G)
    (Nat.le_of_lt (Nat.lt_mul_div_succ _ pd)) (by unfold r;omega : J≤r)
    (by omega) u.district u.len (by omega) u.cover bound bill coin lim
    (Nat.mul_div_le _ _) fr (Nat.le_succ _) pv z.weight

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Purse.start
#print axioms Aperture101.Burst.Meter.Policy.start
#print axioms Aperture101.Burst.Meter.Gallery.winning
#print axioms Aperture101.Burst.Meter.Gallery.reject
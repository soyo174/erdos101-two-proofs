import PaletteCrops101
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

theorem tiny_smaller (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {j n:Nat} (h:j≤n) :
    tiny K n≤tiny K j := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [←eq];exact Std.le_refl _
  have y:=tiny_pos K j
  exact Std.le_of_lt (Meridian.invsmall y (by
    have bound:=cast_le (K:=K) (show j+1≤n by omega)
    unfold tiny
    rw [Field.inv_inv,Semiring.natCast_succ n]
    grind only))

/-- The joint re-cut must work on arbitrarily many indices in the same
outer ultrafilter. It need not sample every individual square. -/
def Fruit (w:Runway π A H Q H₀) (C:Piece V) (Z₃:V→Fin (m+3)→K)
    (D d r j T B M v₀ Δ:Nat) (β η γ:K) (hot:Piece V→Prop) :=
  (∀n:Nat,n≤C.1.length→n≤w.slot→Parked π A H D d r n (w.place C hot)) ∧
  ∀b:Piece V,hot b→
    ∃w':Runway π A H d d,∃ε:K,j≤w'.side ∧ j≤w'.slot ∧ w'.x=w.x ∧ w'.y=w.y ∧ w'.Z=w.Z ∧
      0<ε ∧ ε≤tiny K j ∧ Prize w' b T B M v₀ Δ β η ε ∧
      stamp_value B β η ε w'.x b=m+3 ∧ Own A m w'.x w'.y w'.Z Z₃ b γ

theorem Policy.basket (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (h:Gallery α ws c₀ G B₀ M v₀ 2 (m+3) β η)
    (pd:0<d) (d₁:G*G*tally A H≤d) (d₂:M*(2*B₀)*tally A H≤d)
    (f:Exchange α ws d B₀ (ordinary ws) (Req ws c₀ Z₃)) :
    ∃β' η' γ:K,0<β' ∧ 0<η' ∧ 0<γ ∧
      ∀j:Nat,∃r:Nat,(j≤r ∧ 0<r) ∧ α.p (fun i=>∃hot:Piece V→Prop,
        Fruit (ws i) (c₀ i) (Z₃ i) (theater G cost throttle) d r j throttle B₀ M v₀ Δ β' η' γ hot) := by
  obtain ⟨β',η',γ,a,b,c,q,y⟩:=f
  obtain ⟨N,_,δ,z,pick⟩:=p.second_pick pd a b d₁ d₂
  refine ⟨β',η',γ,a,b,c,?_⟩
  intro j
  let r:=N+q+j+4*d+1
  obtain ⟨ε,e,w,x⟩:=fit_margin _ _ z (tiny_pos K j)
  refine ⟨r,⟨by unfold r;omega,Nat.succ_pos _⟩,?_⟩
  apply α.more (α.both (y r (by unfold r;omega) ε e) (h.1 (fence v₀ r+N+j)))
  rintro i ⟨⟨u,l,v,m₁⟩,i₁,i₂⟩
  obtain ⟨_,_,_,pr,eq⟩:=h.2 i
  obtain ⟨one,two⟩:=pick u (by unfold r;omega) (by unfold r;omega) e w
    (by omega) (by omega) pr v l
  refine ⟨_,one,?_⟩
  intro t a
  obtain ⟨w',hr,hi,hx,hy,hz,pr',eq'⟩:=two t a
  have nz:=m₁ _ pr.member _ a.1 rfl
  refine ⟨w',ε,by unfold r at hr;omega,by omega,hx,hy,hz,e,x,pr',eq'.trans eq,?_⟩
  rw [hx,hy,hz]
  exact nz

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Gallery.grow (h:Gallery α ws c₀ G B₀ M v₀ v m β η) (n:Nat) :
    α.p (fun i=>n≤(c₀ i).1.length ∧ n≤(ws i).slot) := by
  apply α.more (h.1 (G*n+n))
  rintro i ⟨p,q⟩
  obtain ⟨_,_,_,t,_⟩:=h.2 i
  have z:=((ws i).paid.measure t.member t.weight).1
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_lt
  intro f
  have e:=Nat.mul_le_mul_left G (Nat.le_of_lt f)
  omega

variable {a₀:Nat→Piece V} {hot₀:Nat→Piece V→Prop} {side:Nat→Nat}

theorem Fruit.diagonal (cp:Supremum K) (u:Extra V K)
    (a:0<d) (bp:0<β) (ep:0<η) (gp:0<γ)
    (lid:Lid π A H B₀ M v₀) (boost:(Δ+3)*(throttle*throttle)<M)
    (z:∀n,Fruit (ws n) (c₀ n) (Z₃ n) D d (side n) (b₀+n)
      throttle B₀ M v₀ Δ β η γ (hot₀ n))
    (hit:∀n,hot₀ n (a₀ n)) :
    Readout A m (fun n=>(ws n).place (c₀ n) (hot₀ n)) a₀ Z₃ := by
  let f:=Germ.free
  have one (n:Nat):=(z n).2 _ (hit n)
  let w:=fun n=>choose (one n)
  have pick (n:Nat):=choose_spec (choose_spec (one n))
  have h:Gallery f w a₀ throttle B₀ M v₀ Δ (m+3) β η:=by
    constructor
    · intro N
      apply f.tails
      refine ⟨N,?_⟩
      intro n v
      obtain ⟨j,k,_⟩:=pick n
      unfold w
      exact ⟨Nat.le_trans (by omega) j,Nat.le_trans (by omega) k⟩
    intro n
    obtain ⟨_,_,_,_,_,g,x,t,p,_⟩:=pick n
    exact ⟨_,g,Std.le_trans x (tiny_smaller _ (by omega)),t,p⟩
  apply h.resolve cp u lid boost a a bp ep gp (fun n=>(pick n).2.2.2.2.2.2.2.2.2)
  intro n
  obtain ⟨_,_,x,y,g,_⟩:=pick n
  exact ⟨x.symm,y.symm,g.symm⟩

theorem Policy.ground (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (cp:Supremum K) (u:Extra V K)
    (h:Gallery α ws c₀ G B₀ M v₀ 2 (m+3) β η)
    (pd:0<d) (d₁:G*G*tally A H≤d) (d₂:M*(2*B₀)*tally A H≤d)
    (f:Exchange α ws d B₀ (ordinary ws) (Req ws c₀ Z₃)) :
    Ground π A m α (fun n=>(ws n).site) c₀ Z₃ := by
  obtain ⟨β',η',γ,b,e,g,all⟩:=p.basket h pd d₁ d₂ f
  let side:=fun j=>choose (all j)
  let crop (j i:Nat):=Fruit (ws i) (c₀ i) (Z₃ i) (theater G cost throttle) d (side j) j
    throttle B₀ M v₀ Δ β' η' γ
  let hot (j i:Nat):Piece V→Prop :=
    if v:∃L,crop j i L then choose v else fun _=>False
  let ok (j i:Nat) := crop j i (hot j i)
  refine ⟨H,theater G cost throttle,d,pd,side,fun _=>0,hot,ok,
    fun j=>(choose_spec (all j)).1,?_,?_⟩
  · intro j n
    apply α.more (α.both (choose_spec (all j)).2 (h.grow n))
    rintro i ⟨l,k,q⟩
    have a:∃L,crop j i L:=l
    have y:ok j i:=by unfold ok hot; rw [dif_pos a]; exact choose_spec a
    exact ⟨y,y.1 n k q⟩
  intro b₁ i _ y C hit
  exact Fruit.diagonal (ws:=fun j=>ws (i j)) (c₀:=fun j=>c₀ (i j))
    (Z₃:=fun j=>Z₃ (i j)) (D:=theater G cost throttle) (side:=fun j=>side (b₁+j))
    (hot₀:=fun j=>hot (b₁+j) (i j)) (b₀:=b₁) cp u pd b e g p.reserve.limit p.boost
    (fun j=>y j) (fun j=>(hit j).1)

theorem Policy.foundry (p:Policy π A H G cost throttle B₀ M v₀ Δ)
    (cp:Supremum K) (ap:0<A)
    (s:Standard V K) (keep:Preserve V K) (change:Extra V K) :
    Foundry π := by
  obtain ⟨d,β,η,pd,b,e,j,r⟩:=p.start cp s
  obtain ⟨m,γ,g,test,t⟩:=r.sample cp ap e b j
  let α:=Germ.free
  obtain ⟨idx,X,Y,W,_,sel⟩:=Trial.select cp test (fun _ _=>True)
    (fun n=>(test n).inside.all (fun _=>True.intro))
  refine ⟨A,m,β,γ,ap,b,g,test,α,idx,X,Y,W,sel α,
    p.optimal cp change (fun n=>t n (idx n)) pd b e (sel α),
    fun _ _=>True,fun n=>(test n).inside.all (fun _=>True.intro),?_⟩
  intro i _
  obtain ⟨ws,eq,h,l⟩:=tickets (idx:=i) (tests:=test) (fun n=>t n (i n)) cp α
  have same:(fun n=>(test n).line (i n))=fun n=>(ws n).site:=funext fun n=>(eq n).symm
  rw [same]
  let d':=G*G*tally A H+M*(2*B₀)*tally A H+1
  have dp:0<d':=Nat.succ_pos _
  apply p.ground cp change h dp (by unfold d';omega) (by unfold d';omega)
  refine keep pd pd b e g h.1 (h.issued cp) ?_ l d' dp
  intro n
  obtain ⟨_,_,_,z,_⟩:=h.2 n
  exact z.member

theorem opening_of_exchanges (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (s:Standard V K) (keep:Preserve V K) (change:Extra V K) :
    OpeningOne V K := by
  apply opening_of_foundries cp
  intro R D _ b π q
  obtain ⟨n,x⟩:=Sundial.arch cp R
  let A:=n+1
  have l:R≤(A:K):=by unfold A;rw [Semiring.natCast_succ];grind only
  have high:Dense (A:K) D π:=by
    intro i
    obtain ⟨S,T,x,y,Z,j,g,h,k⟩:=q i
    refine ⟨S,T,x,y,Z,j,?_,h,k⟩
    exact ⟨g.gr,g.th,g.sh,g.gp,fun p m=>(g.bx p m).widen l⟩
  obtain ⟨_,_,_,_,_,_,_,p⟩:=rate_plan law cg bar cp high (Nat.succ_pos _) b
  exact p.foundry cp (Nat.succ_pos _) s keep change

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Policy.basket
#print axioms Aperture101.Burst.Meter.Fruit.diagonal
#print axioms Aperture101.Burst.Meter.Policy.ground
#print axioms Aperture101.Burst.Meter.Policy.foundry
#print axioms Aperture101.Burst.Meter.opening_of_exchanges
import PaletteFoundry101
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

/-- A fixed-stage coupon for the number of independent columns.
The zero coupon gives the base score B with no fitting problem. -/
def Coupon (B:Nat) (β η ε:K) (x:V→K) (a:Piece V) (j:Nat) : Prop :=
  j≤B ∧ (j=0 ∨ ∃f:V→Fin j→K,
    (∀i∈a.1,∀u,Box β (f i u)) ∧ Checkpoint a.1 f η ∧
    ∀u,∃S,Soft a.2 x (fun i=>f i u) S ε)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem top_paid (B:Nat) (β η ε:K) (x:V→K) (a:Piece V) :
    ∃i:Nat,i∈part (List.range (B+1)) (Coupon B β η ε x a) ∧
    ∀j∈part (List.range (B+1)) (Coupon B β η ε x a),j≤i :=
  Radar.high (u:=part (List.range (B+1)) (Coupon B β η ε x a))
    (List.ne_nil_of_mem (a:=0) (mem.mpr ⟨List.mem_range.mpr (by omega),Nat.zero_le _,.inl rfl⟩))
    (fun v:Nat=>v)

def stamp_value (B:Nat) (β η ε:K) (x:V→K) (a:Piece V) : Nat :=
  choose (top_paid B β η ε x a)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stamp_spec (B:Nat) (β η ε:K) (x:V→K) (a:Piece V) :
    Coupon B β η ε x a (stamp_value B β η ε x a) ∧
      ∀j,Coupon B β η ε x a j→j≤stamp_value B β η ε x a := by
  unfold stamp_value
  refine ⟨(mem.mp (choose_spec (top_paid B β η ε x a)).1).2,?_⟩
  intro j z
  exact (choose_spec (top_paid B β η ε x a)).2 j (mem.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le z.1),z⟩)

def worth (B:Nat) (β η ε:K) (x:V→K) (a:Piece V) : Nat :=
  B + stamp_value B β η ε x a

/-- A scale-k family on one *original* instance. Independent
densities, roster lengths and supplied column matrices are allowed.
All charges, including clipped ranks, are integers. -/
structure Mint (π:Motion.Beacon.Sample V K) (A H Q d k i:Nat)
    (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K) (F:List (Piece V)) : Prop where
  origin : π i s t x
  sisters : Sisters s t x y Z A H F Prod.fst Prod.snd
  diameter : Spread s t x y Z F Prod.snd k
  quota : (F.flatMap Prod.fst).length≤budget A H*k
  width : ∀a∈F,a.1⊆s ∧ Strong a.1 a.2 d ∧ (∀p∈a.1,Used a.2 p) ∧ k≤Q*a.1.length

def wages (B:Nat) (β η ε:K) (x:V→K) (F:List (Piece V)) :=
  parent_credit F (worth B β η ε x) Prod.snd

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem wages_bounds (B:Nat) (β η ε:K) (x:V→K) (F:List (Piece V)) :
    B*(F.flatMap Prod.snd).length≤wages B β η ε x F ∧
    wages B β η ε x F≤(2*B)*(F.flatMap Prod.snd).length := by
  rw [all_length]
  unfold wages parent_credit worth
  rw [←factoring,←factoring]
  constructor
  · exact mass_mono (fun _ _=>Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  apply mass_mono
  intro a _
  exact Nat.mul_le_mul_right _ (by have:=(stamp_spec B β η ε x a).1.1;omega)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mint.ceiling (u:Mint π A H Q d k i₀ s t x y Z F)
    (B:Nat) (β η ε:K) :
    wages B β η ε x F≤(2*B)*(budget A H*budget A H)*(k*k) := by
  apply Nat.le_trans (wages_bounds _ _ _ _ _ _).2
  rw [Nat.mul_assoc (2*B)]
  apply Nat.mul_le_mul_left
  rw [all_length]
  have b := u.quota
  rw [all_length] at b
  rw [show budget A H*budget A H*(k*k)=budget A H*k*(budget A H*k) by ac_rfl]
  apply Nat.le_trans _ (Nat.mul_le_mul b b)
  apply Nat.le_trans _ (score_sq F (fun a=>a.1.length))
  exact mass_mono (fun a m=>by
    have h:=(Array101.Hol.Physical.sides (u.sisters.raw a m).gr).2.2
    rw [Nat.pow_two] at h
    exact h)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Launch.mint (v:Launch s t x y Z A D F) (o:π i₀ s t x) :
    Mint π A (16*D) (8*D) (4*D) s.length i₀ s t x y Z F := by
  refine ⟨o,v.sheets,fun e _ f _=>v.near e f,Nat.le_trans v.size
    (Nat.le_mul_of_pos_left _ (show 0<budget A (16*D) by unfold budget;omega)),?_⟩
  intro a h
  obtain ⟨b,c,d,e,_⟩:=v.piece a h
  exact ⟨b.subset,c,d,e⟩

/-- M units per unit normalized mass. An admissible level must recur
arbitrarily far out in the input sequence and at arbitrarily large
sides, while the column fitting errors become arbitrarily small.
All other constants except M and the rank clip are local to this
single level, but are chosen before the error. -/
def Persistent (π:Motion.Beacon.Sample V K) (A H B M a:Nat) : Prop :=
  ∃Q d:Nat,∃β η:K,0<Q ∧ 0<d ∧ 0<β ∧ 0<η ∧
  ∀N:Nat,∀ε:K,0<ε→∃k i:Nat,∃s t x y Z F,
    N≤k ∧ N≤i ∧ Mint π A H Q d k i s t x y Z F ∧
    a*(k*k) ≤ M*wages B β η ε x F

theorem Persistent.launch (u:Dense (A:K) D π) (ap:0<A) (dp:0<D)
    (den:2*D*v₀≤M*B₀) :
    Persistent π A (16*D) B₀ M v₀ := by
  refine ⟨8*D,4*D,1,1,by omega,by omega,by grind,by grind,?_⟩
  intro N ε _
  obtain ⟨s,t,x,y,Z,n,raw,heavy,o⟩:=u (N+8*D)
  obtain ⟨F,j⟩:=founders raw ap dp (by omega) heavy
  refine ⟨_,_,_,_,_,_,_,_,by omega,by omega,j.mint o,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left v₀ j.mass)
  rw [show ∀k:Nat,v₀*(2*D*k)=2*D*v₀*k by intro k;ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_right _ den)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (wages_bounds _ _ _ _ _ _).1

theorem Persistent.bound (u:Persistent π A H B₀ M v₀) :
    v₀≤M*(2*B₀*(budget A H*budget A H)) := by
  obtain ⟨Q,d,β,η,_,_,_,_,arrive⟩:=u
  obtain ⟨k,i,_,_,_,_,_,_,n,_,j,b⟩:=arrive 1 1 (by grind)
  have h:=Nat.le_trans b (Nat.mul_le_mul_left M (j.ceiling B₀ β η 1))
  rw [←Nat.mul_assoc M] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos n n)

/-- The upper test applies to *all* rosters once Q,d and the
positivity margins are fixed, not merely to one sequence. -/
def Lid (π:Motion.Beacon.Sample V K) (A H B M a:Nat) : Prop :=
  ∀Q d:Nat,∀β η:K,0<Q→0<d→0<β→0<η→
  ∃N:Nat,∃ε:K,0<ε ∧ ∀{k i:Nat} {s t x y Z F},
    N≤k→N≤i→Mint π A H Q d k i s t x y Z F→
    M*wages B β η ε x F < (a+1)*(k*k)

theorem peak (u:Dense (A:K) D π) (ap:0<A) (dp:0<D) (B M a:Nat) (p:2*D*a≤M*B) :
    ∃z:Nat,a≤z ∧ Persistent π A (16*D) B M z ∧ Lid π A (16*D) B M z := by
  let Good:=Persistent π A (16*D) B M
  let m:=M*(2*B*(budget A (16*D)*budget A (16*D)))
  let l:=part (List.range (m+1)) Good
  have all (j:Nat) (g:Good j):j∈l:=
    mem.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le g.bound),g⟩
  have inL:=all a (Persistent.launch u ap dp p)
  obtain ⟨z,h,k⟩:=Radar.high (List.ne_nil_of_mem inL) (fun j:Nat=>j)
  refine ⟨z,k a inL,(mem.mp h).2,?_⟩
  intro Q d β η pq pd pb pe
  apply Classical.byContradiction
  intro no
  apply Nat.not_succ_le_self z
  apply k (z+1)
  apply all
  refine ⟨Q,d,β,η,pq,pd,pb,pe,?_⟩
  intro N ε e
  apply Classical.byContradiction
  intro never
  apply no
  refine ⟨N,ε,e,?_⟩
  intro k i s t x y Z F l₁ l₂ ok
  exact Nat.lt_of_not_le (fun a=>never ⟨k,i,s,t,x,y,Z,F,l₁,l₂,ok,a⟩)

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.stamp_spec
#print axioms Aperture101.Burst.Meter.Mint.ceiling
#print axioms Aperture101.Burst.Meter.Persistent.launch
#print axioms Aperture101.Burst.Meter.peak

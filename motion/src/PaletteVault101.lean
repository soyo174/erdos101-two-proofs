import PaletteMint101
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

theorem Coupon.mono (h:Coupon B₀ β η ε x C m) (b:β≤γ) (e:η₁≤η) (r:ε≤δ) :
    Coupon B₀ γ η₁ δ x C m := by
  refine ⟨h.1,h.2.imp_right ?_⟩
  rintro ⟨f,c,q,w⟩
  refine ⟨f,fun i m j=>(c i m j).widen b,fun a d=>q a (fun i m=>(d i m).widen e),?_⟩
  intro j
  obtain ⟨S,s⟩:=w j
  exact ⟨S,s.widen r⟩

theorem worth.mono (x:V→K) (C:Piece V) (B:Nat) (b:β≤γ) (e:η₁≤η) (r:ε≤δ) :
    worth B β η ε x C ≤ worth B γ η₁ δ x C :=
  Nat.add_le_add_left ((stamp_spec _ _ _ _ _ _).2 _ ((stamp_spec _ _ _ _ _ _).1.mono b e r)) _

theorem mass_bonus {f g:I→Nat} (h:∀i∈l,f i≤g i) (z:z₀∈l)
    (a:f z₀+k≤g z₀) : mass l f+k≤mass l g := by
  induction l with
  | nil=>simp at z
  | cons i l ih=>
    rw [mass_cons,mass_cons]
    have j:=h i List.mem_cons_self
    have r:=fun b m=>h b (List.mem_cons.mpr (.inr m))
    rcases List.mem_cons.mp z with eq|m
    · subst i
      have b:= mass_mono r
      omega
    have b:=ih r m
    omega

theorem mass_concat {T:Type} (l:List I) (F:I→List T) (f:T→Nat) :
    mass (l.flatMap F) f = mass l (fun i=>mass (F i) f) := by
  have split (u v:List T) : mass (u++v) f = mass u f+mass v f := by
    induction u with
    | nil=>simp [mass_nil]
    | cons i u ih=>rw [List.cons_append,mass_cons,ih,mass_cons,Nat.add_assoc]
  induction l with
  | nil=>simp [mass_nil]
  | cons i l ih=>rw [List.flatMap_cons,split,ih,mass_cons]

/-- The induction invariant keeps every sibling; the exception earns one
extra unit per *row* on just one child, without needing nodup of the sheets. -/
def Priceable (l:List I) (price:I→Nat) (cuts:I→Point→List (Piece V))
    (take:I→Piece V→Prop) (p:Point) (B:Nat) (β η ε:K) (x:V→K) : Prop :=
  ∀i∈l,∀a∈open_at p cuts take i,price i≤worth B β η ε x a

theorem Priceable.mono (h:Priceable l price cuts take p B₀ β η ε x)
    (b:β≤γ) (e:η₁≤η) (r:ε≤δ) : Priceable l price cuts take p B₀ γ η₁ δ x :=
  fun _ m a t=>Nat.le_trans (h _ m _ t) (worth.mono x a B₀ b e r)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Priceable.sheet (h:Priceable l price cuts take p B₀ β η ε x) (m:z₀∈l) :
    price z₀ * picked (cuts z₀) (take z₀) p ≤ wages B₀ β η ε x (open_at p cuts take z₀) := by
  unfold picked wages parent_credit
  rw [all_length,←factoring]
  exact mass_mono (fun a n=>Nat.mul_le_mul_right _ (h _ m a n))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Priceable.lower (h:Priceable l price cuts take p B₀ β η ε x) :
    cell_credit l price cuts take p ≤ wages B₀ β η ε x (l.flatMap (open_at p cuts take)) := by
  unfold cell_credit wages parent_credit
  rw [mass_concat]
  exact mass_mono (fun _ m=>h.sheet m)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Priceable.bonus (h:Priceable l price cuts take p B₀ β η ε x)
    (m:z₀∈l) (found:C∈open_at p cuts take z₀)
    (more:price z₀+1≤worth B₀ β η ε x C) :
    cell_credit l price cuts take p + C.2.length ≤
      wages B₀ β η ε x (l.flatMap (open_at p cuts take)) := by
  unfold cell_credit wages parent_credit
  rw [mass_concat]
  apply mass_bonus (fun _ u=>h.sheet u) m
  unfold picked
  rw [all_length,←factoring]
  apply mass_bonus (fun a v=>Nat.mul_le_mul_right _ (h _ m a v)) found
  simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right C.2.length more

theorem Sisters.issue (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (pr:0<r) (pk:4≤k') (p:Point) (take:I→Piece V→Prop)
    (o:π i₀ s t x) (w:r≤Q*(k'+1)) :
    Mint π A H Q d r i₀ s t x y Z (l.flatMap (open_at p cuts take)) := by
  obtain ⟨a,b,c,_,z⟩:=v.new_scale g pr pk p take
  refine ⟨o,a,b,c,?_⟩
  intro i m
  obtain ⟨strong,lt,used,_⟩:=z i m
  refine ⟨?_,strong,used,Nat.le_trans w (Nat.mul_le_mul_left _ lt)⟩
  intro j n
  obtain ⟨e,u,r⟩:=used _ n
  exact incident_mem v.true_chart.gr ((a.sub _ m).subset u) r

def chalk (v M r:Nat) := ((v+1)*(r*r))/M

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Priceable.ceiling (h:Priceable l price cuts take p B₀ β η ε x)
    (pm:0<M) (b:M*wages B₀ β η ε x (l.flatMap (open_at p cuts take)) < (v₀+1)*(r*r)) :
    cell_credit l price cuts take p ≤ chalk v₀ M r := by
  apply (Nat.le_div_iff_mul_le pm).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h.lower) (Nat.le_of_lt b)

theorem high_point (h:highest grid (cuts z₀) (take z₀) (cell_credit l price cuts take)
      (chalk v₀ M r) gap r throttle C)
    (pm:0<M) (pt:0<throttle) (k:throttle*throttle*gap≤r*r) :
    ∃p,p∈grid ∧ C∈open_at p cuts take z₀ ∧
      (v₀+1)*(r*r) ≤ M*(cell_credit l price cuts take p+C.2.length) := by
  obtain ⟨t,w,p,m,n,h⟩:=h
  refine ⟨p,m,mem.mpr ⟨n,t⟩,?_⟩
  have d:=Nat.le_of_mul_le_mul_left (Nat.le_trans k w) (Nat.mul_pos pt pt)
  unfold debt chalk at h
  rw [Nat.mul_comm M]
  exact Nat.le_of_lt (Nat.lt_mul_of_div_lt (by omega) pm)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Priceable.saturated (h:Priceable l price cuts take p B₀ β η ε x)
    (m:z₀∈l) (found:C∈open_at p cuts take z₀)
    (pay:price z₀≤B₀+u)
    (b:M*wages B₀ β η ε x (l.flatMap (open_at p cuts take)) < (v₀+1)*(r*r))
    (w:(v₀+1)*(r*r) ≤ M*(cell_credit l price cuts take p+C.2.length)) :
    ¬Coupon B₀ β η ε x C (u+1) := by
  intro q
  have e : price z₀+1≤worth B₀ β η ε x C := by
    unfold worth
    have f:=(stamp_spec _ _ _ _ _ _).2 _ q
    omega
  exact Nat.not_le_of_gt b (Nat.le_trans w (Nat.mul_le_mul_left _ (h.bonus m found e)))

/-- A contender remains valid even if the column bounds are enlarged,
the inverse threshold is weakened, or other simultaneous gains occur.
The resident chart, all other prices, and the scale may vary each time. -/
def Contender (π:Motion.Beacon.Sample V K) (A H B M v Q d m:Nat)
    (β η:K) (x:V→K) (C:Piece V) (N:Nat) (ε:K) : Prop :=
  ∃k i:Nat,∃s t y Z F,N≤k ∧ N≤i ∧ Mint π A H Q d k i s t x y Z F ∧
    ∀γ η₁:K,β≤γ→η₁≤η→Coupon B γ η₁ ε x C (m+1)→
      (v+1)*(k*k) ≤ M*wages B γ η₁ ε x F

theorem Sisters.contender (v:Sisters s t x y Z A H l labels marks)
    (g:∀i∈l,Districts s (marks i) (zone s t x y Z r) x y Z A H d k' r (cuts i))
    (pr:0<r) (pk:4≤k') (o:π i₀ s t x) (w:r≤Q*(k'+1)) (N₁:N≤r) (N₂:N≤i₀)
    (q:∀p∈grid,Priceable l price cuts take p B₀ β η ε x)
    (z:z₀∈l) (pay:price z₀≤B₀+m)
    (h:highest grid (cuts z₀) (take z₀) (cell_credit l price cuts take)
      (chalk v₀ M r) gap r throttle C)
    (pm:0<M) (pt:0<throttle) (k:throttle*throttle*gap≤r*r) :
    Contender π A H B₀ M v₀ Q d m β η x C N ε := by
  obtain ⟨p,j,b,c⟩:=high_point h pm pt k
  refine ⟨_,_,_,_,_,_,_,N₁,N₂,v.issue g pr pk p take o w,?_⟩
  intro γ η₁ ae be c₀
  exact Nat.le_of_not_lt fun a=>
    (q _ j).mono ae be (Std.le_refl _) |>.saturated z b pay a c <| c₀

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Priceable.bonus
#print axioms Aperture101.Burst.Meter.Sisters.issue
#print axioms Aperture101.Burst.Meter.Sisters.contender

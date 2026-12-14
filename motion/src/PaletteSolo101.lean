import PaletteLoss101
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

variable {J₀:Nat} {hot:Piece V→Prop}
/-- Single-sheet assertion. The ambient stamp grid remains the same for
all sheets. Only the height used in the inverse test is local. -/
def Carries (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ m:Nat} {β η:K}
   {α:Ultra} {ws:Nat→Runway π A H Q H₀} {c:Nat→Piece V} {Z₃:Nat→V→Fin (m+3)→K},
    0<Q→0<H₀→0<β→0<η→Growing α ws→
    (∀n,c n∈(ws n).F)→Design α ws c Z₃ β η→
    ∀d J:Nat,0<d→0<J→∃γ:K,0<γ ∧ ∃N:Nat,∀r:Nat,N≤r→
      α.p (fun n=>Loss (ws n) d r J (c n) (fun b=>
        Own A m (ws n).x (ws n).y (ws n).Z (Z₃ n) b γ))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Coupon.less (z:Coupon B₀ β η ε x C k) (b:m≤k) (a:m≤M) :
    Coupon M β η ε x C m := by
  induction b with
  | refl=>exact ⟨a,z.2⟩
  | step _ ih=>
    apply ih
    obtain ⟨l,u|⟨f,o,q,t⟩⟩:=z
    · omega
    let g:=fun i j=>f i (Fin.succ j)
    refine ⟨by omega,.inr ⟨g,fun _ h j=>o _ h _,?_,fun j=>t j.succ⟩⟩
    intro v u j
    have r:=q (leadIn 0 v) (fun i h=>by
      have e:f i=leadIn (f i 0) (g i):=by
        funext j
        cases j using Fin.cases <;> simp [leadIn,g]
      rw [e,leadIn_dot,show f i 0*0+dot (g i) v=dot (g i) v by grind only]
      exact u i h) j.succ
    simpa only [leadIn,Fin.cases_succ] using r

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Loss.inner {alt:Piece V→Prop} (p:C∈w₀.F)
    (h:Loss w₀ d r J₀ C hot) (u:∀b:Piece V,b.1⊆C.1→b.2.Sublist C.2→hot b→alt b) :
    Loss w₀ d r J₀ C alt := by
  intro piles y
  apply Nat.le_trans _ (h piles y)
  apply Nat.mul_le_mul_left
  apply part_shrink
  intro e me
  obtain ⟨b,x,q,t⟩:=me
  have g:=y.cut (zone w₀.s w₀.t w₀.x w₀.y w₀.Z r e)
  have l:b.2.Sublist C.2:=( (g.guests b x).2.trans List.filter_sublist)
  refine ⟨b,x,q,fun r=>t (u b ?_ l r)⟩
  intro i n
  obtain ⟨_,z,j⟩:=(g.active b x).2 i n
  exact incident_mem (w₀.paid.sisters.raw _ p).gr (l.subset z) j

theorem Own.coupon
    (h:Own A m x y Z Z₂ c' γ) (u:c'.1⊆C.1) (v:c'.2.Sublist C.2)
    (p:Braced A m ⟨s,t,x,y,Z,hot⟩ C Z₂ β η ε) (ep:0<ε) (bg:(A:K)+1≤β) :
    Coupon (m+3) β γ ε x c' (m+3) := by
  obtain ⟨d,Y,W,g,h⟩:=h
  refine ⟨Nat.le_refl _,.inr ⟨facade x Y (extras Z₂),facade_bound g bg
    (fun _ z _=>p.small _ (u z) _),h,?_⟩⟩
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩,
          ⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩,⟨W,?_⟩,?_⟩
  · intro e me j
    dsimp only
    rw [g.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
    unfold Box
    grind only
  intro j
  obtain ⟨S,b⟩:=p.column j.succ.succ.succ
  exact ⟨S,b.restrict v⟩


theorem Growing.sheet (h:Growing α ws) (m:∀n,c₀ n∈(ws n).F) :
    α.p (fun n=>∃d Y W,Gauge (c₀ n).1 (c₀ n).2 (ws n).x (ws n).y (ws n).Z (A:K) d Y W) := by
  apply α.more (h (4*Q+1))
  intro n l
  let a:=c₀ n
  obtain ⟨_,_,used,size⟩:=(ws n).paid.width _ (m n)
  have s:4<a.1.length:=Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le (show 4*Q<(ws n).side from l.1)
      (by rw [Nat.mul_comm Q] at size;exact size))
  have two:2≤a.2.length:=by
    have v : a.1 ⊆ a.2.flatMap vertices := by
      intro i r
      obtain ⟨e,q,p⟩:=used i r
      exact List.mem_flatMap.mpr ⟨_,q,vertex_eq.mpr p⟩
    have b:=((ws n).paid.sisters.raw _ (m n)).gr.nv.length_le_of_subset v
    change a.1.length ≤ (a.2.flatMap vertices).length at b
    have eq : (a.2.flatMap vertices).length=a.2.length*4 := by
      rw [all_length]
      exact mass_const a.2 4
    omega
  exact fresh ((ws n).paid.sisters.raw _ (m n)) (ws n).paid.sisters.positive two used

theorem Issued.fix (h:Issued α ws B₀ β η) (cs:Nat→Piece V) :
    ∃j:Nat,j≤B₀ ∧ α.p (fun n=>(ws n).value (cs n)=B₀+j) ∧
      ∀ε:K,0<ε→α.p (fun n=>Coupon B₀ β η ε (ws n).x (cs n) j) := by
  obtain ⟨j,l,u⟩:=α.some (List.range (B₀+1))
    (fun n j=>(ws n).value (cs n)=B₀+j) (by
      apply α.more (h 1 (by grind only))
      rintro n ⟨δ,_,_,z⟩
      refine ⟨_,List.mem_range.mpr
        (Nat.lt_succ_of_le (stamp_spec B₀ β η δ (ws n).x (cs n)).1.1),?_⟩
      rw [z];rfl)
  refine ⟨_,Nat.le_of_lt_succ (List.mem_range.mp l),u,?_⟩
  intro ε e
  apply α.more (α.both u (h _ e))
  rintro n ⟨k,δ,_,l,q⟩
  rw [q,worth] at k
  rw [←Nat.add_left_cancel k]
  exact (stamp_spec _ _ _ _ _ _).1.mono (Std.le_refl _) (Std.le_refl _) l

theorem Growing.design (cp:Supremum K)
    (h:Growing α ws) (u:∀n,c₀ n∈(ws n).F) (ep:0<η)
    (z:∀ε:K,0<ε→α.p (fun n=>Coupon B₀ β η ε (ws n).x (c₀ n) k))
    (p:m+3≤k ∨ m=0) :
    ∃β' η':K,0<β' ∧ (A:K)+1≤β' ∧ 0<η' ∧
      ∃Z:Nat→V→Fin (m+3)→K, Design α ws c₀ Z β' η' := by
  obtain ⟨β',η',b,l,t,v,d,i⟩:=raise_limits A η β ep
  obtain ⟨γ,g,a⟩:=brace V m A l b d
  have get (ε:K) (w:0<ε):α.p (fun n=>∃Z,Braced A m (ws n).site (c₀ n) Z β' γ ε):=by
    apply α.more (α.both (h.sheet u) (z _ w))
    rintro n ⟨y,f⟩
    apply a (B:=m+3) y w
    rcases p with r|r
    · exact (f.mono t v (Std.le_refl _)).less r (Nat.le_refl _)
    subst m
    obtain ⟨_,_,_,j⟩:=y
    exact j.basic_coupon (Nat.le_refl _) d i w
  obtain ⟨Z,zh⟩:=Meridian.diagonal (fun _ _=>0) (fun n k Z=>Braced A m (ws n).site
    (c₀ n) Z β' γ (tiny K k)) (A:=α) (fun k=>get _ (tiny_pos K k))
  refine ⟨β',γ,b,d,g,Z,?_⟩
  intro ε e
  obtain ⟨k,small⟩:=Ultra.exists_at (tiny_follows (A:=α) cp ε e)
  apply α.more (zh k)
  rintro n ⟨l,v,z⟩
  exact z.weaken (Std.le_trans (tiny_smaller K v) (by unfold Box at small;grind only))


theorem Carries.pay (p:Carries V K) (cp:Supremum K) (a:0<Q) (b:0<H₀)
    (h:Growing α ws) (m:∀n,c₀ n∈(ws n).F) (ep:0<η)
    (z:Issued α ws B₀ β η) (l:0<d) (f:0<J₀) :
    Individual α ws c₀ d J₀ B₀ (ordinary ws) (FlatFee V K) := by
  obtain ⟨k,o,v,q⟩:=z.fix c₀
  obtain ⟨β,η,z₁,t,z₂,Z,u⟩:=h.design cp m ep q (m:=k-3) (by omega)
  obtain ⟨γ,g,N,y⟩:=p a b z₁ z₂ h m u _ _ l f
  refine ⟨β,γ,1,z₁,g,by grind only,N,?_⟩
  intro r w ε i
  apply α.more (α.both (y _ w) (α.both v (u _ i)))
  rintro n ⟨h',v',z'⟩
  apply h'.inner (m n)
  intro c a b p
  refine ⟨?_,trivial⟩
  unfold ordinary
  rw [v',worth]
  apply Nat.add_le_add_left
  apply (stamp_spec _ _ _ _ _ _).2 k
  exact (p.coupon a b (s:=(ws n).s) (t:=(ws n).t) (hot:=fun _=>True) z' i t).less (by omega) o

theorem Carries.standard (p:Carries V K) (cp:Supremum K) : Standard V K := by
  intro π A H Q H₀ B β η α ws a b _ v g z h d l
  apply combine a l g h (fun _ _ _ _ _ _ _=>trivial)
  intro c m
  exact p.pay cp a b g m v z l (Nat.mul_pos l (Nat.mul_pos a (by unfold budget;omega)))

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Coupon.less
#print axioms Aperture101.Burst.Meter.Loss.inner
#print axioms Aperture101.Burst.Meter.Own.coupon
#print axioms Aperture101.Burst.Meter.Growing.sheet
#print axioms Aperture101.Burst.Meter.Issued.fix
#print axioms Aperture101.Burst.Meter.Growing.design
#print axioms Aperture101.Burst.Meter.Carries.pay
#print axioms Aperture101.Burst.Meter.Carries.standard
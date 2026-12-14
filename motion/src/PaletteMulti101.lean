import PaletteSolo101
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

theorem part_either (l:List I) {f g h:I→Prop} (u:∀i,h i→f i∨g i) :
    (part l h).length≤(part l f).length+(part l g).length := by
  induction l with
  | nil=>simp [part]
  | cons i l ih=>
    change (part l h).length≤(part l f).length+(part l g).length at ih
    unfold part at ih ⊢
    have z:=u i
    by_cases a:h i <;> by_cases b:f i <;> by_cases c:g i <;>
      simp only [List.filter_cons,decide_eq_true_eq, a,b,c,if_true,if_false,List.length_cons] <;> grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Loss.together {alt:Piece V→Prop}
    (h:Loss w₀ d r (2*J₀) C hot) (p:Loss w₀ d r (2*J₀) C alt) :
    Loss w₀ d r J₀ C (fun c=>hot c ∧ alt c) := by
  intro piles y
  have l:=h piles y
  have z:=p piles y
  rw [Nat.mul_assoc] at l z
  have a:J₀*(stock C.2 (zone w₀.s w₀.t w₀.x w₀.y w₀.Z r) piles (fun c=>¬hot c)).length+
         J₀*(stock C.2 (zone w₀.s w₀.t w₀.x w₀.y w₀.Z r) piles (fun c=>¬alt c)).length≤
         w₀.side*w₀.side:=by omega
  apply Nat.le_trans _ a
  rw [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply part_either
  rintro e ⟨c,x,t,q⟩
  by_cases z:hot c
  · exact .inr ⟨c,x,t,fun l=>q ⟨z,l⟩⟩
  exact .inl ⟨c,x,t,z⟩

theorem Own.easier (h:Own A m x y Z Z₂ C γ) (l:δ≤γ) :
    Own A m x y Z Z₂ C δ := by
  obtain ⟨d,Y,W,g,k⟩:=h
  exact ⟨d,Y,W,g,fun a s=>k a (fun _ m=>(s _ m).widen l)⟩

theorem Carries.preserve (p:Carries V K) (cp:Supremum K) : Preserve V K := by
  intro π A H Q H₀ B m β η γ α ws c Z₃ a b q v i g z mem design d l
  apply combine_from a l g (fun n=>⟨_,mem n⟩)
  · exact fun _ _ t _ _ _ h e=>(h e).easier t
  intro cs use
  let J:=d*(Q*budget A H)
  have jp:0<2*J:=Nat.mul_pos (by omega) (Nat.mul_pos l (Nat.mul_pos a (by unfold budget;omega)))
  obtain ⟨ξ,h,N,y⟩:=p a b q i g mem design _ _ l jp
  obtain ⟨β,η,u,o,t,_,M,j⟩:=p.pay cp a b g use v z l jp
  refine ⟨β,η,ξ,o,t,h,N+M,?_⟩
  intro r w ε e
  apply α.more (α.both (j r (by omega) ε e) (y r (by omega)))
  rintro n ⟨f,k⟩
  change Loss _ _ _ _ _ _ at f ⊢
  by_cases r:cs n=c n
  · rw [←r] at k
    exact (f.together k).improve (fun _ z=>⟨z.1.1,fun _=>z.2⟩)
  have no:Loss (ws n) d _ (2*J) (cs n) (fun _=>True):=
    f.improve (fun _ _=>trivial)
  exact (f.together no).improve (fun _ z=>⟨z.1.1,fun e=>(r e).elim⟩)

theorem Design.thickness (u:Design α ws c₀ Z₃ β η) (ep:0<η) (bp:0<β) :
    Thick α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) (m+3) := by
  have v:=u 1 (by grind only)
  exact ⟨Z₃,independent ep (α.more v (fun _ z=>z.test)),fun j=>
    ⟨⟨β,Std.le_of_lt bp,α.more v (fun _ z _ l=>z.small _ l j)⟩,
    fun ε pe=>α.more (u ε pe) (fun _ z=>z.column j)⟩⟩

/-- The excess test has no prices, no cap, and no competing sheets.
It asks for a single extra column on almost all the original marks
of a single specified sheet, assuming a motion obstruction there. -/
def Surplus (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀{π:Motion.Beacon.Sample V K} {A H Q H₀ k:Nat}
   {α:Ultra} {ws:Nat→Runway π A H Q H₀} {c:Nat→Piece V},
    0<Q→0<H₀→Growing α ws→(∀n,c n∈(ws n).F)→
    ∀p:Nat→K,∀Y:Nat→V→K,∀W:Nat→Quad V→K×K,
    α.p (fun i=>let w:=ws i;let b:=c i;
      Gauge b.1 b.2 w.x w.y w.Z (A:K) (p i) (Y i) (W i))→
    Thick α (fun i=>(c i).1) (fun i=>(c i).2) (fun i=>(ws i).x) k→
    ¬Thick α (fun i=>(c i).1) (fun i=>(c i).2) (fun i=>(ws i).x) (k+1)→
    ¬Unwinds α (fun i=>(c i).1) (fun i=>(c i).2) (fun i=>(ws i).x) Y W→
    ∀d J:Nat,0<d→0<J→∃β η:K,0<β ∧ 0<η ∧ ∃N:Nat,∀r:Nat,N≤r→
      ∀ε:K,0<ε→α.p (fun n=>Loss (ws n) d r J (c n) (fun b=>
        Coupon (k+1) β η ε (ws n).x b (k+1)))

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Gallery.fixed (u:Gallery α ws c₀ G B₀ M v₀ v m β η) (n:Nat) :
    c₀ n∈(ws n).F ∧ m<B₀ ∧ (ws n).value (c₀ n)=B₀+m := by
  obtain ⟨_,_,_,z,h⟩:=u.2 n
  exact ⟨z.member,h ▸ z.hi,by rw [z.priced,worth,h]⟩

theorem Gallery.ample (u:Gallery α ws c₀ G B₀ M v₀ v m β η) (cp:Supremum K)
    (l:3≤m) (ep:0<η) :
    Thick α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) m := by
  obtain ⟨k,_,h,w⟩:=(u.issued cp).fix c₀
  obtain ⟨n,r⟩:=Ultra.exists_at h
  have q:=(u.fixed n).2.2
  have eq:k=m:=by omega
  subst k
  obtain ⟨_,_,b,_,z,_,x⟩:=u.1.design cp (fun n=>(u.fixed n).1) ep w (m:=m-3) (.inl (by omega))
  have t:=Design.thickness x z b
  rwa [Nat.sub_add_cancel l] at t

theorem Surplus.extra (s:Surplus V K) (p:Carries V K) (cp:Supremum K) : Extra V K := by
  intro π A H Q H₀ G B M v₀ v m β η α ws c a b _ k j h D Y W u r y d l
  have mem:=fun n=>(h.fixed n).1
  apply combine_from a l h.1 (fun n=>⟨_,mem n⟩) (fun _ _ _ _ _ _ _=>trivial)
  intro cs use
  let J:=d*(Q*budget A H)
  have jp:0<J:=Nat.mul_pos l (Nat.mul_pos a (by unfold budget;omega))
  rcases α.side (fun n=>cs n=c n) with eq|ne
  · obtain ⟨β',η',z₁,z₂,N,t⟩:=s a b h.1 mem D Y W u (h.ample cp j k) r y d J l jp
    refine ⟨_,_,1,z₁,z₂,by grind only,N,?_⟩
    intro i hi ε e
    apply α.more (α.both (t i hi ε e) eq)
    rintro n ⟨x,q⟩
    simp only [q]
    apply x.improve
    intro w b
    refine ⟨?_,trivial⟩
    obtain ⟨_,mn,v⟩:=h.fixed n
    simp only [raised,v,worth,Nat.add_assoc]
    exact Nat.add_le_add_left ((stamp_spec _ _ _ _ _ _).2 _ (b.less (Nat.le_refl _) mn)) _
  obtain ⟨u,v,w,i,f,g,N,t⟩:=p.pay cp a b h.1 use k (h.issued cp) l jp
  refine ⟨u,v,w,i,f,g,N,?_⟩
  intro i hi ε e
  apply α.more (α.both (t i hi ε e) ne)
  rintro n ⟨x,q⟩
  simpa only [Costing,raised,if_neg q,Nat.add_zero,ordinary,FlatFee,J] using x

theorem opening_of_local (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (p:Carries V K) (s:Surplus V K) :
    OpeningOne V K :=
  opening_of_exchanges law cg bar cp (p.standard cp) (p.preserve cp) (s.extra p cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Carries.preserve
#print axioms Aperture101.Burst.Meter.Design.thickness
#print axioms Aperture101.Burst.Meter.Gallery.ample
#print axioms Aperture101.Burst.Meter.Surplus.extra
#print axioms Aperture101.Burst.Meter.opening_of_local
import PaletteBeams101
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

open Array101
open Array101.Reed (Height low diff product linked lift_y tall gain crossLift room)
open Array101.Wave (Lift Normed z_link)
open Array101.Hol (yes total_plus total_mono count_total)
open Array101.Abel (selected)
open Meridian (role_distinct)
variable {U₁ V₁:V→K} {S₁:Quad V→K×K} {j₁:Role}

open Array101.Reed (altitude datum elevate)
variable {ss:Nat→List V} {tt:Nat→List (Quad V)}
  {YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}
variable {coord₁ coord₂ coord₃:Nat→V→K} {ρ₁ ρ₂ ρ₃:V→K} {r₁:Mode V K}

variable {dir:Nat→Quad V→V→Fin k→K} {dir₀:Quad V→V→Fin k→K}

/-- Uniform boundedness and vanishing variation, even when the grid
cell is selected after seeing all values at a fixed mesh. -/
structure Gentle (w:Runway π A H Q H₀) (C:Piece V)
    (G:Quad V→V→Fin k→K) (r:Nat) (β ε:K):Prop where
  bound : ∀e∈C.2,∀i∈C.1,∀j,Box β (G e i j)
  shifts : ∀b:Piece V,b.2.Sublist C.2→Crowds w r b→∀e∈b.2,∀f∈b.2,
    ∀i∈C.1,∀j,Box ε (G f i j-G e i j)
  soft : ∀b:Piece V,b.2.Sublist C.2→Crowds w r b→∀e∈b.2,
    ∀j,∃S,Soft b.2 w.x (fun i=>G e i j) S ε

def Mild (α:Ultra) (ws:Nat→Runway π A H Q H₀) (c:Nat→Piece V)
    (G:Nat→Quad V→V→Fin k→K) : Prop :=
  ∃β:K, 0<β ∧ (A:K)+1≤β ∧ ∀r:Nat,∀ε:K,0<ε→
    α.p (fun n=>Gentle (ws n) (c n) (G n) r β ε)

theorem Band.mild (u:Band α ws c₀ p₀ YY WW Z₀ η) : Mild α ws c₀ (fun n _=>Z₀ n) := by
  obtain ⟨β,p,d⟩:=soft_frame (f:=fun n=>(ws n).site) u.gauge u.extras u.check
  have b:=u.cast
  refine ⟨β+((A:K)+1),by grind only,by grind only,?_⟩
  intro r ε ep
  have v:=α.every (List.finRange m)
    (fun n j=>∃S,Soft (c₀ n).2 (ws n).x (fun i=>Z₀ n i j) S ε)
    (fun j _=>(u.extras j).2 ε ep)
  apply α.more (α.both d.size v)
  rintro n ⟨a,y⟩
  refine ⟨fun _ _ i h j=>?_,fun _ _ _ _ _ _ _ _ _ _=>by unfold Box;grind only,?_⟩
  · have t:Box β (Z₀ n i j):=a i h j.succ.succ.succ
    exact t.widen (by grind only)
  intro B l _ e _ j
  obtain ⟨S,q⟩:=y j (List.mem_finRange j)
  exact ⟨_,q.restrict l⟩

theorem Band.further (u:Band α ws c₀ p₀ YY WW Z₀ η)
    (cp:Supremum K)
    (a:Flicker α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(ws n).x) WW wave) :
    Mild α ws c₀ (combined WW Z₀ wave) := by
  obtain ⟨β,p,l,v⟩:=u.mild
  obtain ⟨⟨B,b,bnd⟩,err⟩:=a
  refine ⟨β+2*B,by grind only,by grind only,?_⟩
  intro r ε ep
  obtain ⟨δ,h,eq⟩:=Aperture101.scale_down (show 0<B+1 by grind only) ep
  apply α.more (α.both (v r _ ep) (α.both bnd (α.both (err _ h) (α.both u.gauge (u.close cp r h)))))
  rintro n ⟨y,m,⟨S,o⟩,g,c⟩
  have sm {e f:Quad V} (me:e∈(c₀ n).2) (mf:f∈(c₀ n).2)
      (near:Near r (post (ws n).s (ws n).t (ws n).x (ws n).y (ws n).Z e)
        (post (ws n).s (ws n).t (ws n).x (ws n).y (ws n).Z f)) (i:V) (mi:i∈(c₀ n).1):
      Box (δ*B) (((WW n f).1-(WW n e).1)*(wave n).u i) :=
    ((c _ me _ mf near).1).prod (m _ mi).1
  constructor
  · intro e me i z
    simp only [combined,leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
    refine ⟨?_,fun j=>(y.bound _ me _ z j).widen (by grind only)⟩
    have q:=(g.bounded e me).1.prod (m _ z).1
    have t:=(m _ z).2
    unfold anchored Box
    unfold Box at q t
    grind only
  · intro x l t e me f mf i z
    simp only [combined,leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
    refine ⟨?_,y.shifts _ l t _ me _ mf i z⟩
    have q:=sm (l.subset me) (l.subset mf) (t _ me _ mf) _ z
    unfold anchored Box
    unfold Box at q
    grind only
  intro x l t e me
  simp only [combined,leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨S,?_⟩,y.soft _ l t _ me⟩
  intro f mf j
  have z:=o f (l.subset mf) j
  have q:=sm (l.subset me) (l.subset mf) (t _ me _ mf) _
    ((raw_chart g.raw).1 _ (l.subset mf) j)
  unfold anchored Box
  unfold Box at z q
  grind only

theorem Beam.mild (h:Beam α ws c₀ dir) (cp:Supremum K) : Mild α ws c₀ dir := by
  cases h with
  | plain u=>exact u.mild
  | active u f _=>exact u.further cp f

theorem Gentle.passes
    (h:Gentle w₀ C dir₀ r β ε) (bg:(A:K)+1≤β) (ep:0<ε)
    (u:c'.1⊆C.1) (v:c'.2.Sublist C.2) (l:Crowds w₀ r c')
    (p:Pass w₀ dir₀ γ c') :
    Coupon (k+3) β γ ε w₀.x c' (k+3) := by
  obtain ⟨e,me,d,Y,W,g,a⟩:=p
  refine ⟨Nat.le_refl _,.inr ⟨facade w₀.x Y (dir₀ e),facade_bound g bg
    (fun _ z _=>h.bound _ (v.subset me) _ (u z) _),a,?_⟩⟩
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  refine ⟨⟨fun _=>(0,1),fun _ _ _=>by unfold Box;grind only⟩,
        ⟨fun _=>(1,0),fun _ _ _=>by unfold Box;grind only⟩,⟨W,?_⟩,h.soft _ v l e me⟩
  intro e me j
  dsimp only
  rw [g.raw.sh _ me (name j e) (by cases j <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name])]
  unfold Box
  grind only

theorem Holds.ticket (h:Holds α ws c₀ dir) (b:Mild α ws c₀ dir)
    (p:∀n,c₀ n∈(ws n).F) (d J:Nat) (dp:0<d) (jp:0<J):
    ∃β γ:K,0<β ∧ 0<γ ∧ ∃N:Nat,∀r:Nat,N≤r→
      ∀ε:K,0<ε→α.p (fun n=>Loss (ws n) d r J (c₀ n) (fun a=>
        Coupon (k+3) β γ ε (ws n).x a (k+3))) := by
  obtain ⟨β,ep,bg,u⟩:=b
  obtain ⟨γ,g,N,v⟩:=h d J dp jp
  refine ⟨β,γ,ep,g,N+1,?_⟩
  intro r l ε b
  apply α.more (α.both (v r (by omega)) (u r _ b))
  rintro n ⟨z,q⟩
  exact z.cell (p n) (by omega) (fun _=>q.passes bg b)

theorem Adherence.surplus (h:Adherence V K) (law:NoCode V K) (cg:Cages V K)
    (bar:Barrier V K) (cp:Supremum K) : Surplus V K := by
  intro π A H Q H₀ k α ws c qp hp g a p Y W u r l no
  obtain ⟨m,rfl,Z,z,_,_,η,ep,ch⟩:=Motion.Foyer.optimal cp u r l
  have f:Band α ws c p Y W Z η:=⟨qp,hp,g,a,u,z,ep,ch⟩
  obtain ⟨w,t,v⟩:=f.remote law cg bar cp no
  have y:=Beam.active f t v
  exact (h y).ticket (y.mild cp) a

/-- Only the single inherited hyperplane concentration problem
remains, with the same quantifiers for motion and static columns. -/
theorem opening_of_adherence (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (p:Adherence V K) : OpeningOne V K :=
  opening_of_local law cg bar cp p.carries (p.surplus law cg bar cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Band.mild
#print axioms Aperture101.Burst.Meter.Band.further
#print axioms Aperture101.Burst.Meter.Beam.mild
#print axioms Aperture101.Burst.Meter.Gentle.passes
#print axioms Aperture101.Burst.Meter.Holds.ticket
#print axioms Aperture101.Burst.Meter.Adherence.surplus
#print axioms Aperture101.Burst.Meter.opening_of_adherence
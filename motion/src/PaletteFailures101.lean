import PaletteNormals101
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

variable {F₀:Ridgeway V K} {p:Quad V×Piece V} {J₁:V→Fin W→K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem facade_scalars (sY:Scalar P x Y) (extra:∀j,Scalar P x (fun i=>J₁ i j)) :
    ∀j,Scalar P x (fun i=>facade x Y J₁ i j) := by
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  exact ⟨⟨fun _=>0,fun _=>1,fun _ _ _=>by grind only⟩,
    ⟨fun _=>1,fun _=>0,fun _ _ _=>by grind only⟩,sY,extra⟩

theorem facade_bound (c:Gauge s t x y Z (A:K) d₀ Y w)
    (bg:(A:K)+1≤β) (b:∀i∈s,∀j,Box β (J₁ i j)) :
    ∀i∈s,∀j,Box β (facade x Y J₁ i j) := by
  intro i m
  have hn:=cast_le (K:=K) (Nat.zero_le A)
  rw [Semiring.natCast_zero] at hn
  simp only [facade,trio,Fin.forall_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
  exact ⟨by unfold Box;grind only,(c.raw.bx i m).widen (by grind only),
    (c.height i m).widen bg,b i m⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Active.mother (a:Active s E t P B x y Z A G k r C)
    (raw:Raw S P x y Z (A:K)) : C.1⊆S := by
  intro i m
  obtain ⟨e,z,w⟩:=a.used i m
  exact incident_mem raw.gr (a.marks.subset z) w

/-- On a tile coming from a failed inherited frame test, an actual
hyperplane obstruction is certified. No lower bound is required on
the spread of the child in its mother's chart. -/
theorem Deck.failure
    (j:Deck s E t F₀.P U B F₀.x F₀.y F₀.Z h δ A G N n k m M H₀ r event bb deck card)
    (ml:p∈deck) (ar:Arena E F₀.P F₀.x F₀.y F₀.Z A G) (pk:4<k)
    (raw:Raw F₀.S F₀.P F₀.x F₀.y F₀.Z (A:K))
    (cols:∀z,Scalar F₀.P F₀.x (fun i=>J₁ i z))
    (bg:(A:K)+1≤β) (bd:∀i∈F₀.S,∀l,Box β (J₁ i l))
    (height:Array101.Chime.depth F₀.S F₀.P F₀.x≤W+3)
    (small:ballotBox (A:K) (η+(W:K)*(β*γ))<1) (ep:γ<1)
    (fail:∀a,event a→¬Budget (W+3) β η F₀ a) :
    Oblique F₀.x (card p) (fun _=>J₁) γ (η+8*((A:K)+1)*((A:K)+1)*δ) := by
  obtain ⟨ev,u⟩:=j.tags p ml
  obtain ⟨d₀,Y,w,g⟩:=fresh u.raw ar.size (count_active u pk) u.used
  have c:=u.mother raw
  have b:∀i∈p.2.1,∀l,Box β (J₁ i l):=fun _ x=>bd _ (c x)
  have failed:¬Checkpoint p.2.1 (facade F₀.x Y J₁) η:=fun yes=>
    fail _ ev ⟨height,facade _ Y J₁,facade_scalars (g.mother ar.shines) cols,
      facade_bound g bg b,yes⟩
  have eq:=(j.oblique (ξ:=0) ml g J₁ (fun _=>J₁) small ep b
    (fun _ _ _ _ _=>by unfold Box;grind only) failed)
  simpa only [Semiring.mul_zero,Semiring.add_zero] using eq

/-- Exact finite bill for cutting out all Budget failures together.
The columns and grid are arbitrary; the estimate is in the same row
units as the score calculation. Constants referring to each tile
are absent from the RHS unless the entire tile passes the displayed
hyperplane test. -/
theorem Sisters.audit (q:Sisters s t x y Z A H l labels marks)
    (iz:z₀∈l) (e:Quad V) (me:e∈marks z₀) (b:Nat) (pb:0<b)
    (locality:∀f∈marks z₀,Near b (post s t x y Z e) (post s t x y Z f))
    (g:0<G) (districts:Districts s (marks z₀) (zone s t x y Z r) x y Z A H H₀ k' r piles)
    (pk:4<k) (kr:k≤r) (kk:k≤k') (pk₀:k*k≤(marks z₀).length)
    (rd:radial A δ) (pn:0<N) (ang:(A:K)≤δ*(N:K))
    (n m:Nat) (pm:0<m) (W:Nat) (J₁:V→Fin W→K)
    (cols:∀z,Scalar (marks z₀) x (fun i=>J₁ i z))
    (bg:(A:K)+1≤β) (bd:∀i∈labels z₀,∀j,Box β (J₁ i j))
    (height:Array101.Chime.depth (labels z₀) (marks z₀) x≤W+3)
    (small:ballotBox (A:K) (η+(W:K)*(β*γ))<1) (ep:γ<1) :
    let P:=marks z₀
    let c:=zone s t x y Z r
    let M:=budget A H*r/(k'+1)
    let f:Ridgeway V K:=⟨labels z₀,P,x,y,Z,fun _=>True⟩
    let dead:=fun a=>¬Budget (W+3) β η f a
    ∃E:List V,E.Sublist s ∧ E.length≤budget A H*b ∧ Listens s E P x y Z ∧
      Arena E P x y Z A G ∧
    ∃U:List (Quad V), U.Sublist P ∧
      G*((stock P c piles dead).length-U.length)≤4*(E.length*E.length) ∧
    ∃h B bb deck card,Crown E P U B x y Z h A G N k δ ∧
      Deck s E t P U B x y Z h δ A G N n k m M H₀ r dead bb deck card ∧
      (∀p∈deck,Oblique x (card p) (fun _=>J₁) γ (η+8*((A:K)+1)*((A:K)+1)*δ)) ∧
      n*(k*k)*(stock P c piles dead).length ≤
        n*(k*k)*mass deck (fun p=>(card p).length)+
        n*(k*k)*((4*(E.length*E.length))/G)+
        (k*k)*(E.length*E.length*(strips A (flap A)*(9*M)))+
        (n*m*(9*M))*(toll2 A G N*P.length) := by
  intro P c M f dead
  obtain ⟨E,es,cap,hear,ar,L,lp,fee,all⟩:=q.sieve iz e me b pb locality G g
  have kl:k≤E.length:=by
    have d:=(Array101.Hol.Physical.sides ar.graph).2.2
    rw [Nat.pow_two] at d
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge (Nat.le_trans pk₀ d)
      (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
  obtain ⟨h,o⟩:=all _ pk kl
  obtain ⟨loss,nth⟩:=o districts kr kk dead
  obtain ⟨B,cr,take⟩:=nth _ rd N pn ang
  obtain ⟨bb,deck,card,j⟩:=take _ _ pm
  have ul:(stock L c piles dead).Sublist L:=List.filter_sublist
  refine ⟨E,es,cap,hear,ar,_,ul.trans lp,?_,h,B,bb,deck,card,cr,j,?_,?_⟩
  · apply Nat.le_trans _ fee
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.add_comm]
    exact loss
  · intro p hit
    exact j.failure (F₀:=f) hit ar pk (q.raw _ iz) cols bg bd height small ep (fun _ h=>h)
  have rem:P.length-L.length≤(4*(E.length*E.length))/G :=
    (Nat.le_div_iff_mul_le g).mpr (by rw [Nat.mul_comm];exact fee)
  have sum:(stock P c piles dead).length ≤ (stock L c piles dead).length+
      ((4*(E.length*E.length))/G) :=
    Nat.le_trans loss (Nat.add_le_add_left rem _)
  have bill:=Nat.mul_le_mul_left (n*(k*k)) sum
  rw [Nat.mul_add] at bill
  have pq:=j.pack.count
  apply Nat.le_trans bill
  apply Nat.le_trans (Nat.add_le_add_right pq _)
  generalize n*(k*k)*((4*(E.length*E.length))/G) = v
  exact Nat.le_of_eq (by unfold M P;ac_rfl)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Deck.failure
#print axioms Aperture101.Burst.Meter.Sisters.audit
import PaletteShares101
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

variable {cards:List (List (Quad V))}

theorem Oblique.relax (h:Oblique x P dir₀ γ η) (l:η≤ε) :
    Oblique x P dir₀ γ ε := by
  obtain ⟨a,b,v,p,q,j,m,r⟩:=h
  exact ⟨a,b,v,p,q,j,m,fun _ e _ z=>(r _ e _ z).widen l⟩

theorem Gentle.oblique
    (q:Gentle w₀ C dir₀ r β ξ) (mb:C∈w₀.F)
    (j:Deck w₀.s E w₀.t C.2 U B w₀.x w₀.y w₀.Z h δ A G N n v m M d r
      (fun b=>¬Pass w₀ dir₀ η b) bb deck card)
    (pk:4<v) (small:ballotBox (A:K) (η+(k:K)*(β*γ))<1) (ep:γ<1)
    (low:η+8*((A:K)+1)*((A:K)+1)*δ+(k:K)*ξ≤ε) :
    ∀p∈deck,Oblique w₀.x (card p) dir₀ γ ε := by
  intro p b
  obtain ⟨fail,u⟩:=j.tags _ b
  have w:=w₀.paid.sisters
  obtain ⟨d₀,Y,y,g⟩:=fresh u.raw w.positive (count_active u pk) u.used
  obtain ⟨e,me⟩:=List.exists_mem_of_length_pos u.extra
  have n:=u.inside me
  have sub:=u.mother (w.raw _ mb)
  apply Oblique.relax _ low
  refine j.oblique b g (dir₀ e) dir₀ small ep
    (fun _ z=>q.bound _ (u.marks.subset n) _ (sub z)) ?_
    (fun z=>fail ⟨_,n,_,_,_,g,z⟩)
  intro f mf i a
  exact q.shifts _ u.marks u.near _ n _ (u.inside mf) _
    (sub (incident_mem u.raw.gr (u.inside mf) a))

def Linked (w:Runway π A H Q H₀) (C:Piece V) (g:Quad V→K×K) (r:Nat) (ε:K) :=
  ∀e∈C.2,∀f∈C.2,
    Near r (post w.s w.t w.x w.y w.Z e) (post w.s w.t w.x w.y w.Z f)→
    Box ε ((g f).1-(g e).1) ∧ Box ε ((g f).2-(g e).2)

/-- Conversion to simultaneous cards. No expansion or exactness is
assumed for any card. The angle cutoff u and the minimum number m
of its marks have no effect on the density or the moment constant. -/
theorem scrape (b:C∈w₀.F) (sb:0<w₀.side)
    (grow:v*v≤C.2.length) (pk:4<v) (pr:v≤r) (kk:v≤r/d) (dp:0<d)
    (rate:SplitRate A (budget A H) (budget A H*d) J₀ G n B₀)
    (bill:4*J₀*m*(9*(budget A H*d))*(toll2 A G N)*((budget A H)*(budget A H))≤v*v)
    (mp:0<m) (rd:radial A δ) (pn:0<N) (ang:(A:K)≤δ*(N:K))
    (narrow:2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1)
    (q:Gentle w₀ C dir₀ r β ξ)
    (a:Linked w₀ C w r ε)
    (small:ballotBox (A:K) (η+(k:K)*(β*γ))<1) (ep:γ<1)
    (low:η+8*((A:K)+1)*((A:K)+1)*δ+(k:K)*ξ≤ε)
    (bad:¬Loss w₀ d r J₀ C (Pass w₀ dir₀ η)) :
    ∃cards,Cards C.1 C.2 w₀.x w B₀ m u ε cards ∧
      ∀c∈cards,Oblique w₀.x c dir₀ γ ε := by
  let dead:=fun c=>¬Pass w₀ dir₀ η c
  let z:=zone w₀.s w₀.t w₀.x w₀.y w₀.Z r
  have ex:∃piles,Districts w₀.s C.2 z w₀.x w₀.y w₀.Z A H d (r/d) r piles ∧
      w₀.side*w₀.side<J₀*(stock C.2 z piles dead).length:=by
    exact Classical.byContradiction (fun no=>bad (fun piles p=>
      Nat.le_of_not_gt (fun h=>no ⟨piles,p,h⟩)))
  obtain ⟨piles,j,loss⟩:=ex
  have pos:0<v:=by omega
  obtain ⟨e,me⟩:=List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (Nat.mul_pos pos pos) grow)
  have a₀:=w₀.paid
  have all:∀f∈C.2,f∈w₀.F.flatMap Prod.snd:=fun _ z=>List.mem_flatMap.mpr ⟨_,b,z⟩
  have close:=fun f mf=>a₀.diameter _ (all _ me) f (all _ mf)
  obtain ⟨E,es,cap,hear,ar,L,lp,fee,o⟩:=a₀.sisters.sieve b e me _ sb close G rate.gp
  have bound:= (Hol.Physical.sides ar.graph).2.2
  rw [Nat.pow_two] at bound
  have kl:v≤E.length:=by
    exact Nat.le_of_not_gt (fun no=>Nat.not_lt_of_ge (Nat.le_trans grow bound)
      (Nat.mul_lt_mul_of_lt_of_lt no no))
  obtain ⟨h,o⟩:=o _ pk kl
  obtain ⟨x,nth⟩:=o j pr kk dead
  obtain ⟨B,cr,take⟩:=nth _ rd N pn ang
  obtain ⟨bb,deck,card,f⟩:=take n m mp
  have st:(stock L z piles dead).Sublist L:=List.filter_sublist
  have t:=a₀.sisters.raw _ b
  have nd:=t.gr.nv
  have width:=a₀.width _ b
  have inside:C.1⊆E:=by
    intro i mi
    obtain ⟨g,mg,att⟩:=width.2.2.1 _ mi
    exact incident_mem ar.graph mg att
  have lim:=card_count (C:=budget A H) (r:=r) dp
  have next:=rate.cover (Nat.le_trans (nd.length_le_of_subset (fun _ h=>List.mem_flatMap.mpr ⟨_,b,h⟩))
    a₀.quota) cap bound lim pos bill loss
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr
       (by rw [Nat.add_comm];exact x))) fee) f.pack.count
  refine ⟨deck.map card,f.pack.release ar (st.trans lp).subset nd inside next
    rate.square (Nat.le_trans (costPair.mono lim) rate.cost) ?_ rd.1 narrow,?_⟩
  · intro l ml e me f₁ mf
    have p:=(f.tags l ml).2
    exact a e (p.marks.subset (p.inside me)) f₁ (p.marks.subset (p.inside mf))
      (p.near _ (p.inside me) _ (p.inside mf))
  intro c mc
  obtain ⟨l,t,rfl⟩:=List.mem_map.mp mc
  exact q.oblique b f pk small ep low l t

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Band.many (z:Band α ws c₀ p₀ YY WW Z₀ ζ) (v:Nat) :
    α.p (fun i=>v*v≤(c₀ i).2.length) := by
  let M:=v*v*(8*H₀)
  apply α.more (z.grows.size z.member (M+2))
  intro n b
  have g:=(ws n).paid.sisters.raw _ (z.member n)
  have q:=strong_rate g.gr.nv ((ws n).paid.width _ (z.member n)).2.1 (by omega)
  have m:M≤8*H₀*(c₀ n).2.length:=Nat.le_trans (Nat.le_trans (by omega)
    (Nat.le_mul_of_pos_right _ (by omega))) q
  exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm];exact m) (Nat.mul_pos (by omega) z.strong)

theorem Band.scraping (z:Band α ws c₀ p₀ YY WW Z₀ ζ)
    (cp:Supremum K) (pk:4<v) (pr:v≤r) (kk:v≤r/d) (dp:0<d)
    (rate:SplitRate A (budget A H) (budget A H*d) J₀ G n B₀)
    (bill:4*J₀*m*(9*(budget A H*d))*(toll2 A G N)*((budget A H)*(budget A H))≤v*v)
    (mp:0<m) (rd:radial A δ) (pn:0<N) (ang:(A:K)≤δ*(N:K))
    (narrow:2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1)
    (q:α.p (fun i=>Gentle (ws i) (c₀ i) (dir i) r β ξ))
    (small:ballotBox (A:K) (η+(k:K)*(β*γ))<1) (ep:γ<1)
    (low:η+8*((A:K)+1)*((A:K)+1)*δ+(k:K)*ξ≤ε) (pe:0<ε)
    (bad:α.p (fun i=>¬Loss (ws i) d r J₀ (c₀ i) (Pass (ws i) (dir i) η))) :
    α.p (fun i=>∃cards,Cards (c₀ i).1 (c₀ i).2 (ws i).x (WW i) B₀ m u ε cards ∧
      ∀c∈cards,Oblique (ws i).x c (dir i) γ ε) := by
  apply α.more (α.both bad (α.both q (α.both (z.close cp r pe) (α.both (z.many v) (z.grows 1)))))
  rintro i ⟨a,b,c,h,j,l⟩
  exact scrape (z.member i) j h pk pr kk dp rate bill mp rd pn ang narrow b c small ep low a

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Oblique.relax
#print axioms Aperture101.Burst.Meter.Gentle.oblique
#print axioms Aperture101.Burst.Meter.scrape
#print axioms Aperture101.Burst.Meter.Band.many
#print axioms Aperture101.Burst.Meter.Band.scraping
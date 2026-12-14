import PaletteVault101
import ApertureFoyerQuota101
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

variable {J₀:Type} {cc:Nat→Piece J₀} {x₀:Nat→J₀→K}

/-- If an extra independent column exists along a subsequence then it
can be detected at *any fixed positive tolerance*, with the column
bounds and inverse margin chosen in advance of that tolerance. -/
theorem redeem (cp:Supremum K) (rank:Thick α (fun n=>(cc n).1)
      (fun n=>(cc n).2) x₀ m)
    (lim:m≤B₀) : ∃β η:K,0<β ∧ 0<η ∧
      ∀δ:K,0<δ→α.p (fun n=>Coupon B₀ β η δ (x₀ n) (cc n) m) := by
  obtain ⟨M,h,f⟩:=rank
  obtain ⟨η,p,u⟩:=h.checkpoint cp f
  let b:Fin m→K:=fun j=>choose (f j).1
  have all:=α.every (List.finRange m)
      (fun n j=>∀i∈(cc n).1,Box (b j) (M n i j))
      (fun j _=>(choose_spec (f j).1).2)
  obtain ⟨β,_,mx⟩:=Radar.high (u:=1::(List.finRange m).map b) (by simp) (fun a:K=>a)
  have l:(1:K)≤β:=mx _ List.mem_cons_self
  refine ⟨β,η,by grind only,p,?_⟩
  intro δ pd
  have q := α.every (List.finRange m)
      (fun n j=>∃S,Soft (cc n).2 (x₀ n) (fun i=>M n i j) S δ)
      (fun j _=>(f j).2 _ pd)
  apply α.more (α.both all (α.both u q))
  rintro n ⟨z,t,w⟩
  refine ⟨lim,.inr ⟨M n,?_,t,fun j=>w _ (List.mem_finRange j)⟩⟩
  intro i mi j
  exact (z j (List.mem_finRange j) i mi).widen
    (mx _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange j))))

/-- Different slices need not use the same original chart, labels,
companion counts or grid. Only the constants in the pressure test
and the book-keeping of the *same slice* have to match. -/
def Pressure (π:Motion.Beacon.Sample V K) (α:Ultra) (XX:Nat→V→K)
    (c₀:Nat→Piece V) (m:Nat) : Prop :=
  ∃A H B₀ M v₀ Q d:Nat,∃β η:K,0<Q ∧ 0<d ∧ 0<β ∧ 0<η ∧ m<B₀ ∧
    Lid π A H B₀ M v₀ ∧
    ∀N:Nat,∀ε:K,0<ε→α.p (fun n=>Contender π A H B₀ M v₀ Q d m β η
      (XX n) (c₀ n) N ε)

def Ready (α:Ultra) (XX:Nat→V→K) (c₀:Nat→Piece V) (m:Nat) : Prop :=
  ∀B:Nat,m≤B→∃β η:K,0<β ∧ 0<η ∧ ∀ε:K,0<ε→
    α.p (fun n=>Coupon B β η ε (XX n) (c₀ n) m)

theorem Pressure.reject (h:Pressure π α XX c₀ m) : ¬Ready α XX c₀ (m+1) := by
  obtain ⟨A,H,B,M,v,Q,d,b,e,p,q,g,j,mn,lid,all⟩:=h
  intro rank
  obtain ⟨γ,η₁,ep,pp,high⟩:=rank B mn
  obtain ⟨η₀,a,u,w⟩:∃a:K,0<a ∧ a≤e ∧ a≤η₁:=by
    rcases Std.le_total (a:=e) (b:=η₁) with z|z
    · exact ⟨e,j,Std.le_refl _,z⟩
    exact ⟨η₁,pp,z,Std.le_refl _⟩
  obtain ⟨N,δ,pd,limit⟩:=lid Q d (b+γ) η₀ p q (by grind only) a
  obtain ⟨n,⟨k,i,_,_,_,_,_,pk,pi,mint,bill⟩,extra⟩:=
    Ultra.exists_at (α.both (all N δ pd) (high δ pd))
  exact Nat.not_le_of_gt (limit pk pi mint)
    (bill _ _ (by grind only) u (extra.mono (by grind only) w (Std.le_refl _)))

theorem Pressure.blocks (h:Pressure π α XX c₀ m) (cp:Supremum K) :
    ¬Thick α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) XX (m+1) :=
  fun z=>h.reject (fun _ a=>redeem (cc:=c₀) cp z a)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Coupon.unname {s':List Nat} {t':List (Quad Nat)} {ρ:Nat→V}
    (q:Coupon B₀ β η ε (x∘ρ) (s',t') m) (ok:FixedAt s' t' ρ C)
    (seen:Motion.Ridge.Hull.Seen s' t') :
    Coupon B₀ β η ε x C m := by
  obtain ⟨p,rfl⟩:=ok
  refine ⟨q.1,q.2.imp_right ?_⟩
  rintro ⟨f,size,check,c⟩
  let u:=fun i:V=>if h:∃a∈s',ρ a=i then Classical.choose h else 0
  have b (a:Nat) (l:a∈s'):u (ρ a)=a:=by
    have e:∃j∈s',ρ j=ρ a:=⟨_,l,rfl⟩
    obtain ⟨k,v⟩:=Classical.choose_spec e
    simp only [u,dif_pos e]
    exact p _ k _ l v
  refine ⟨f∘u,?_,?_,?_⟩
  · intro i k j
    obtain ⟨a,m,rfl⟩:=List.mem_map.mp k
    dsimp only [Function.comp_apply]
    rw [b _ m]
    exact size _ m j
  · intro w h j
    exact check w (fun i l=>by
      have v:=h (ρ i) (List.mem_map_of_mem l)
      simpa only [Function.comp_apply,b _ l] using v) j
  intro j
  obtain ⟨S,d⟩:=c j
  refine ⟨S∘rename u,?_⟩
  intro e m i
  obtain ⟨g,n,rfl⟩:=List.mem_map.mp m
  have z:rename u (rename ρ g)=g:=by
    have h (o:Role):u (ρ (name o g))=name o g:=b _ (seen _ n o)
    have a:=h .A
    have c:=h .B
    have d:=h .C
    have f:=h .D
    simp only [name] at a c d f
    simp only [rename,a,c,d,f]
  dsimp only [Function.comp_apply]
  rw [z,renamed,b _ (seen _ n i)]
  exact d g n i

theorem thick_rename (cp:Supremum K)
    {ss:Nat→List Nat} {tt:Nat→List (Quad Nat)} {X₁:Nat→Nat→K}
    (h:α.p (fun n=>FixedAt (ss n) (tt n) (φ n) (c₀ n) ∧
      X₁ n = XX n ∘ φ n ∧ Motion.Ridge.Hull.Seen (ss n) (tt n)))
    (p:Thick α ss tt X₁ m) :
    Ready α XX c₀ m := by
  intro B hB
  obtain ⟨β,η,a,b,c⟩:=redeem (cc:=fun n=>(ss n,tt n)) cp p hB
  refine ⟨β,η,a,b,?_⟩
  intro ε v
  apply α.more (α.both h (c ε v))
  rintro n ⟨⟨o,e,g⟩,r⟩
  rw [e] at r
  exact r.unname o g

theorem Selected.rank_test {tests:Nat→Trial V K A m β η}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K}
    {idx:Nat→Nat}
    (sel:Selected tests α idx X₁ Y₁ W₁) (cp:Supremum K)
    (p:Pressure π α (fun n=>((tests n).line (idx n)).x)
        (fun n=>(tests n).piece (idx n)) m) :
    ¬Thick α (fun n=>(tests n).q.s) (fun n=>(tests n).q.t) X₁ (m+1) := by
  intro q
  apply p.reject
  apply thick_rename cp (φ:=fun n=>(tests n).map (idx n)) _ q
  apply α.more (sel 1 (by grind only))
  intro n h
  obtain ⟨eq,⟨_,_,_,_,z,_⟩,_⟩:=h
  exact ⟨eq,z,(tests n).still.chart.1⟩

theorem Pressure.readout {Z₃:Nat→V→Fin (m+3)→K}
    (v:Pressure π α (fun n=>(f n).x) c₀ (m+3)) (cp:Supremum K) (gp:0<γ)
    (p:α.p (fun n=>Gauge (c₀ n).1 (c₀ n).2 (f n).x (f n).y (f n).Z (A:K)
      (p₀ n) (YY n) (WW n) ∧ Reserved m (Z₃ n) (YY n) (f n).x (c₀ n).1 γ))
    (w:Unwinds α (fun n=>(c₀ n).1) (fun n=>(c₀ n).2) (fun n=>(f n).x) YY WW) :
    Readout A m f c₀ Z₃ :=
  ⟨α,_,gp,_,_,_,p,v.blocks cp,w⟩

theorem Selected.pressurized {tests:Nat→Trial V K A m β η}
    {X₁ Y₁:Nat→Nat→K} {W₁:Nat→Quad Nat→K×K} {idx:Nat→Nat}
    (sel:Selected tests α idx X₁ Y₁ W₁) (cp:Supremum K)
    (p:Pressure π α (fun n=>((tests n).line (idx n)).x)
        (fun n=>(tests n).piece (idx n)) m)
    (w:Unwinds α (fun n=>(tests n).q.s) (fun n=>(tests n).q.t) X₁ Y₁ W₁) :
    Optimal tests α X₁ Y₁ W₁ :=
  ⟨sel.rank_test cp p,w⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Pressure.blocks
#print axioms Aperture101.Burst.Meter.Pressure.readout
#print axioms Aperture101.Burst.Meter.Selected.pressurized
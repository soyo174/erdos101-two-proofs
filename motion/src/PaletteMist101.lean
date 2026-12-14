import PalettePasture101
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

/-- A determinant estimate with no bound on either unknown coefficient
of the best affine fit on the line. -/
theorem determinant {u v w l p q a b:K}
    (x:Box R u) (y:Box R v) (z:Box R w)
    (c:Box ε (l-(a*u+b))) (d:Box ε (p-(a*v+b))) (f:Box ε (q-(a*w+b))) :
    Box (8*R*ε) ((q-l)*(v-u)-(p-l)*(w-u)) := by
  have one:Box (2*R) (v-u):=by unfold Box at x y ⊢;grind only
  have two:Box (2*R) (w-u):=by unfold Box at x z ⊢;grind only
  have three:Box (2*ε) ((q-l)-a*(w-u)):=by unfold Box at c f ⊢;grind only
  have four:Box (2*ε) ((p-l)-a*(v-u)):=by unfold Box at c d ⊢;grind only
  have l:=three.prod one
  have r:=four.prod two
  unfold Box at l r ⊢
  grind only

theorem inherit_box {u:Nat→K} {v:K}
    (l:Follows α u v) (b:α.p (fun n=>Box R (u n))) : Box R v :=
  ⟨Dial.compare (Follows.fixed _ _) l (α.more b (fun _ d=>d.1)),
    Dial.compare l (Follows.fixed _ _) (α.more b (fun _ d=>d.2))⟩

theorem firm (cp:Supremum K) (chart:Chart s t x y Z)
    (b:α.p (fun n=>∀i∈s,Box R (XX n i))) (xx:Reads α s XX x)
    (r:∀ε:K,0<ε→α.p (fun n=>∃S,Soft t (XX n) (zz n) S ε))
    (p:Reads α s zz z₁) : Scalar t x z₁ := by
  let u:=fun e:Quad V=>(z₁ e.b-z₁ e.a)*(x e.b-x e.a)⁻¹
  refine ⟨u,fun e=>z₁ e.a-u e*x e.a,?_⟩
  intro e me j
  have h₁:e.a∈s:=chart.1 _ me .A
  have h₂:e.b∈s:=chart.1 _ me .B
  have h₃:=chart.1 _ me j
  have l:=((p _ h₃).sub (p _ h₁)).prod ((xx _ h₂).sub (xx _ h₁))
  have w:=((p _ h₂).sub (p _ h₁)).prod ((xx _ h₃).sub (xx _ h₁))
  have d:(z₁ (name j e)-z₁ e.a)*(x e.b-x e.a)-(z₁ e.b-z₁ e.a)*(x (name j e)-x e.a)=0 := by
    apply Motion.Foyer.vanish (C:=8*R) cp
    intro ε ep
    apply inherit_box (l.sub w)
    apply α.more (α.both b (r ε ep))
    rintro n ⟨bound,S,raw⟩
    exact determinant (bound _ h₁) (bound _ h₂) (bound _ h₃)
      (raw e me .A) (raw e me .B) (raw e me j)
  have ne:=Field.mul_inv_cancel (Motion.Ridge.Hull.distinct chart.2.1 me)
  unfold u
  grind only

/-- A bounded soft frame in fixed slots, and the corresponding exact
frozen frame. The lower bound survives with any preassigned margin. -/
structure Dried (s:List V) (t:List (Quad V)) (x:V→K)
    (M:V→Fin m→K) (β η:K) : Prop where
  scalar : ∀j,Scalar t x (fun i=>M i j)
  size : ∀i∈s,∀j,Box β (M i j)
  test : Checkpoint s M η

structure Mist (α:Ultra) (s:List V) (t:List (Quad V)) (XX:Nat→V→K)
    (Z₀:Nat→V→Fin m→K) (β η:K) : Prop where
  column : ∀j:Fin m,∀ε:K,0<ε→α.p (fun n=>∃S,Soft t (XX n) (fun i=>Z₀ n i j) S ε)
  size : α.p (fun n=>∀i∈s,∀j,Box β (Z₀ n i j))
  test : α.p (fun n=>Checkpoint s (Z₀ n) η)

theorem Mist.dry (cp:Supremum K) (chart:Chart s t x y Z)
    (b:α.p (fun n=>∀i∈s,Box R (XX n i))) (xx:Reads α s XX x)
    (h:Mist α s t XX Z₀ β η) (lt:γ<η) :
    ∃M:V→Fin m→K,Dried s t x M β γ ∧
      ∀i∈s,∀j,Follows α (fun n=>Z₀ n i j) (M i j) := by
  have get (j:Fin m):∃v,Reads α s (fun n i=>Z₀ n i j) v:=
    bounded_reads cp (R:=β) (fun i mi=>α.more h.size (fun _ d=>d i mi j))
  let M:=fun i j=>choose (get j) i
  have rd (i:V) (u:i∈s) (j:Fin m):Follows α (fun n=>Z₀ n i j) (M i j):=
    choose_spec (get j) i u
  refine ⟨M,⟨(fun j=>firm cp chart b xx (h.column j) (choose_spec (get j))),
    (fun i mi j=>inherit_box (rd _ mi j) (α.more h.size (fun _ d=>d _ mi j))),?_⟩,rd⟩
  intro w eq
  have ok:α.p (fun n=>∀i∈s,Box η (dot (Z₀ n i) w)):=by
    apply α.every s (fun n i=>Box η (dot (Z₀ n i) w))
    intro i mi
    have l:Follows α (fun n=>dot (Z₀ n i) w) (dot (M i) w):=
      Motion.Borsuk.tot_limit (x:=fun n k=>Z₀ n i k*w k) _
        (fun k=>(rd i mi k).prod (Follows.fixed α _))
    apply α.more (l (η-γ) (by grind only))
    intro n v
    have z:=eq i mi
    unfold Box at v z ⊢
    grind only
  obtain ⟨n,p,h⟩:=Ultra.exists_at (α.both h.test ok)
  exact p w h

open Motion.Beacon (rename renamed)

structure Damp (α:Ultra) (c₀:Nat→Piece V) (XX:Nat→V→K)
    (Z₀:Nat→V→Fin m→K) (β η:K) : Prop where
  column : ∀j:Fin m,∀ε:K,0<ε→α.p (fun n=>∃S,Soft (c₀ n).2 (XX n) (fun i=>Z₀ n i j) S ε)
  size : α.p (fun n=>∀i∈(c₀ n).1,∀j,Box β (Z₀ n i j))
  test : α.p (fun n=>Checkpoint (c₀ n).1 (Z₀ n) η)

variable {φ:Nat→Nat→V} {q₀:Mold K}

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Damp.pull {l₀:List Nat} {t₀:List (Quad Nat)}
    (g:Damp α c₀ XX Z₀ β η) (u:α.p (fun n=>FixedAt l₀ t₀ (φ n) (c₀ n))) :
    Mist α l₀ t₀ (fun n=>XX n ∘ φ n) (fun n=>Z₀ n ∘ φ n) β η := by
  constructor
  · intro j ε ep
    apply α.more (α.both u (g.column j ε ep))
    rintro n ⟨d,S,o⟩
    refine ⟨S ∘ rename (φ n),?_⟩
    intro e m p
    have r:=o (rename (φ n) e) (by rw [d.2];exact List.mem_map_of_mem m) p
    rw [renamed] at r
    exact r
  · apply α.more (α.both u g.size)
    rintro n ⟨d,b⟩ i mi
    rw [d.2] at b
    exact b _ (List.mem_map_of_mem mi)
  apply α.more (α.both u g.test)
  rintro n ⟨d,b⟩ a ma
  rw [d.2] at b
  apply b a
  intro i mi
  obtain ⟨z,v,rfl⟩:=List.mem_map.mp mi
  exact ma z v

theorem Still.dried (cp:Supremum K) (st:Still A α f c₀ φ q₀)
    (u:Damp α c₀ (fun n=>(f n).x) Z₀ β η) (lt:γ<η) :
    ∃M:Nat→Fin m→K,Dried q₀.s q₀.t q₀.X M β γ ∧
      ∀i∈q₀.s,∀j,Follows α (fun n=>Z₀ n (φ n i) j) (M i j) := by
  obtain ⟨_,_,_,p,rd⟩:=st.photo
  exact (u.pull p.decoded).dry cp st.chart (R:=(A:K))
    (α.more p.genuine (fun _ g _ z=>g.raw.bx _ (List.mem_map_of_mem z))) rd.1 lt

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Mist.dry
#print axioms Aperture101.Burst.Meter.Still.dried
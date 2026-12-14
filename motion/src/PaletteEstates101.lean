import PalettePromotion101
import ApertureFoyerReturn101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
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


variable {π:Motion.Beacon.Sample V K} {F₀:Ridgeway V K} {line:Nat→Ridgeway V K}
open Motion.Foyer (Accurate Spike)
open Motion.Beacon (rename)
open Motion.Ridge.Hull (Chart Size move)
open Array101.Harp (Scalar Key)
open Array101.Chime (hub)

open Germ (Ultra Follows bounded)
open Motion.Foyer (Reads Enough Proto)
variable {α:Ultra} {a₀:Nat→Piece V} {q₀:Mold K}
  {φ:Nat→Nat→V} {d₀:Nat→K} {Y:Nat→V→K} {w:Nat→Quad V→K×K}
  {l₀:List Nat} {t₀:List (Quad Nat)}

open Array101.Harp (dot dot_linear)
open Motion.Foyer (Robust)
variable {G₁:V→Fin m→K} {R₁ C₁ η ε:K}

/-- The determinant test can be given at a single strictly positive
scale, without a compactness modulus depending on the moving board. -/
def Checkpoint (a:List V) (G:V→Fin m→K) (η:K) : Prop :=
  ∀w:Fin m→K,(∀i∈a,Box η (dot (G i) w)) → ∀j,Box 1 (w j)

theorem Checkpoint.inverse (test:Checkpoint s G₁ η)
    (hp:0<η) (c:C₁*η=1) (ep:0<ε)
    (a:Fin m→K) (small:∀i∈s,Box ε (dot (G₁ i) a)) : ∀j,Box (C₁*ε) (a j) := by
  obtain ⟨t,pt,id⟩:=Aperture101.scale_down ep hp
  let f:=fun j:Fin m=>t*a j
  have bound:∀i∈s,Box η (dot (G₁ i) f) := by
    intro i u
    have eq:=dot_linear (G₁ i) (fun _=>0) a t
    have z:=dot_linear (G₁ i) (fun _=>0) (fun _=>0) 1
    simp only [show ∀x:K,0+x=x by grind,Semiring.one_mul] at eq z
    have b:=Box.prod (show Box t t by unfold Box;grind) (small i u)
    unfold f Box
    unfold Box at b
    grind
  intro j
  have b:=test f bound j
  unfold f Box at b
  have p : C₁*ε*t=1 := by grind
  exact ⟨cancel pt (by grind),cancel pt (by grind)⟩

/-- Mother representatives need only be bounded and uniformly
distinguishable on this actual child. Each individual column is
nevertheless required to be a true scalar on the entire mother. -/
def Budget (m:Nat) (R₁ η:K) (f:Ridgeway V K) (a:Piece V) : Prop :=
  Array101.Chime.depth f.S f.P f.x≤m ∧
  ∃G:V→Fin m→K,(∀j,Scalar f.P f.x (fun i=>G i j)) ∧
    (∀i∈a.1,∀j,Box R₁ (G i j)) ∧ Checkpoint a.1 G η

theorem Budget.on_image (h:Budget m R₁ η F₀ C) (hp:0<η)
    {ψ:Nat→V} (same:FixedAt l₀ t₀ ψ C) (c:C₁*η=1) :
    ∃G:V→Fin m→K,∀ε:K,0<ε→Robust l₀ ψ F₀.P F₀.x G R₁ C₁ ε := by
  obtain ⟨_,G,global,b,test⟩:=h
  have z := same.2
  rw [z] at b test
  refine ⟨G,fun ε pe=>⟨global,(fun _ w=>b _ (List.mem_map_of_mem w)),?_⟩⟩
  intro a u
  apply test.inverse hp c pe a
  intro j n
  obtain ⟨i,x,rfl⟩:=List.mem_map.mp n
  exact u i x

/-- The reverse inequality for the frozen scalar rank, independently
of its upper bound and of any assumption about motions. -/
theorem Still.carries (cp:Supremum K)
    (nc:∀j,Native A H D d r (line j) (a₀ j)) (hp:0<η)
    (mt:∀j,Budget m R₁ η (line j) (a₀ j)) (v:Still A α line a₀ φ q₀) :
    m ≤ Array101.Chime.depth q₀.s q₀.t q₀.X ∧
    Enough q₀.s (Proto α q₀.s φ (fun j=>(line j).P) (fun j=>(line j).x)) m := by
  obtain ⟨⟨d₀,Y,w,p,u,_⟩,chart⟩:=v
  obtain ⟨C,_,c⟩:=Aperture101.scale_down hp (show (0:K)<1 by grind)
  have sub:α.p (fun j=>q₀.t.map (rename (φ j))⊆(line j).P) := by
    apply α.more p.decoded
    intro j u
    have h:=(nc j).2.1
    rw [u.2] at h
    exact h
  have cols (j:Nat):∃G:V→Fin m→K,FixedAt q₀.s q₀.t (φ j) (a₀ j) →
      ∀ε:K,0<ε→Robust q₀.s (φ j) (line j).P (line j).x G R₁ C ε := by
    by_cases d:FixedAt q₀.s q₀.t (φ j) (a₀ j)
    · obtain ⟨G,h⟩:=(mt j).on_image hp d c
      exact ⟨G,fun _=>h⟩
    exact ⟨fun _ _=>0,fun i=>(d i).elim⟩
  have e:Enough q₀.s (Proto α q₀.s φ (fun j=>(line j).P) (fun j=>(line j).x)) m:=
    Proto.test (ZZ:=fun n=>choose (cols n)) (R:=R₁) (C:=C) cp
      (fun ε ep=>α.more p.decoded (fun n same=>choose_spec (cols n) same ε ep))
  exact ⟨Motion.Foyer.Proto.depth_le e u chart sub,e⟩

theorem Still.promoted (cp:Supremum K)
    (nc:∀j,Native A H D d r (line j) (a₀ j)) (hp:0<η)
    (mt:∀j,Budget m R₁ η (line j) (a₀ j)) (v:Still A α line a₀ φ q₀)
    (full:Full q₀.t q₀.X q₀.Y q₀.W) (cap:Array101.Chime.depth q₀.s q₀.t q₀.X ≤ m) :
    Ripe α line φ q₀ := by
  obtain ⟨low,c⟩:=v.carries cp nc hp mt
  exact ⟨full,α.all (fun i=>Nat.le_trans (mt i).1 low),c.mono cap⟩

/-- In the selected sequence of real mothers, inspect only the
high-score, large, retained children of the designated parent. -/
def Sound (A H D d r m:Nat) (line:Nat→Ridgeway V K) : Prop :=
  ∀b:Nat,∀a:Nat→Piece V,
    (∀j,(line (b+j)).hot (a j) ∧ Native A H D d r (line (b+j)) (a j)) →
    ∃α:Ultra,∀φ q,Still A α (fun j=>line (b+j)) a φ q →
      Full q.t q.X q.Y q.W ∧ Array101.Chime.depth q.s q.t q.X≤m

def Estate (π:Motion.Beacon.Sample V K) : Prop :=
  ∃A H D d:Nat,0<A ∧ 0<D ∧ 0<d ∧
    ∀N₀:Nat,∃r:Nat,N₀≤r ∧ D<r ∧ ∃line:Nat→Ridgeway V K,
      (∀N,Parked π A H D d r N (line N)) ∧
      ∃m:Nat,∃R₁ η:K,0<η ∧
        (∀j,∀a,(line j).hot a→Native A H D d r (line j) a→Budget m R₁ η (line j) a) ∧
        Sound A H D d r m line

theorem Estate.promotion (cp:Supremum K) (v:Estate π) : Promotion π := by
  obtain ⟨A,H,D,d,p,o,l,h⟩:=v
  refine ⟨A,H,D,d,p,o,l,?_⟩
  intro N₀
  obtain ⟨r,b,t,line,park,m,R,η,pe,mt,j⟩:=h N₀
  refine ⟨r,b,t,line,park,?_⟩
  intro z a valid
  obtain ⟨α,k⟩:=j z a valid
  refine ⟨α,?_⟩
  intro φ q chart
  obtain ⟨u,g⟩:=k φ q chart
  exact chart.promoted cp (fun i=>(valid i).2) pe
    (fun i=>mt (z+i) _ (valid i).1 (valid i).2) u g

def Estates (V K:Type) [Field K] [LE K] [LT K] : Prop :=
  ∀R:K,∀D:Nat,0≤R→0<D→∀π:Motion.Beacon.Sample V K,Dense R D π→Estate π

theorem opening_of_estates (cp:Supremum K) (v:Estates V K) : OpeningOne V K :=
  opening_of_promotion cp (fun R D a b π p=>(v R D a b π p).promotion cp)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Checkpoint.inverse
#print axioms Aperture101.Burst.Meter.Still.carries
#print axioms Aperture101.Burst.Meter.opening_of_estates

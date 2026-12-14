import PaletteMeetings101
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

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- A family of tiles obeying pointwise disjointness may be tested
after the tiling. In particular no nonnegative mass is gained by
changing the tests after the balls and all their centers are known. -/
theorem Sample.first (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (test:Quad V→Prop) :
    mass D₀ (fun i=>(part (page i) test).length)≤(part U test).length := by
  rw [←all_length]
  have clean : (D₀.flatMap fun i=>part (page i) test).Nodup := by
    have key : ∀l:List (Quad V × I), l ⊆ D₀ → l.Nodup →
        (l.flatMap fun i=>part (page i) test).Nodup := by
      intro l
      induction l with
      | nil=>simp
      | cons i l ih=>
        intro inside nd
        obtain ⟨notmem,nodup⟩:=List.nodup_cons.mp nd
        have b:i∈D₀ := inside List.mem_cons_self
        have rest : l⊆D₀ := fun _ m=>inside (List.mem_cons_of_mem _ m)
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨cell (sm.geometry _ b).gr.nd,ih rest nodup,?_⟩
        intro e pe g pg eq
        obtain ⟨j,m,m'⟩:=List.mem_flatMap.mp pg
        subst g
        exact notmem ((sm.unique i b j (rest m) e (mem.mp pe).1 (mem.mp m').1).symm ▸ m)
    exact key _ (fun _ m=>m) sm.clean
  apply clean.length_le_of_subset
  intro e pe
  obtain ⟨l,m,m'⟩:=List.mem_flatMap.mp pe
  obtain ⟨a,b⟩:=mem.mp m'
  exact mem.mpr ⟨(sm.single _ m _ a).1,b⟩

def visits (s:List (Quad V)) (i:V) := (part s (fun e=>attends e i)).length

def loading (K:Type) [Field K] (s:List (Quad V)) (i j:V) : K :=
    ((visits s i:K)*(visits s j:K))*(s.length:K)⁻¹

theorem visits_vanish (w:¬Used t i) : visits t i=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos pos
  exact w ⟨e,mem.mp m⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem loading_vanish (w:¬present page i j l₀) :
    loading K (page l₀) i j=0 := by
  by_cases r:Used (page l₀) i
  · have q : ¬ Used (page l₀) j:=fun a=>w ⟨r,a⟩
    simp only [loading,visits_vanish q,Semiring.natCast_zero]
    grind
  simp only [loading,visits_vanish r,Semiring.natCast_zero]
  grind

theorem Sample.pair (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (ml:l₀∈D₀) (i j:V) : loading K (page l₀) i j≤((n*n:Nat):K) := by
  have d := (sm.dense _ ml).1
  have pos : 1≤(page l₀).length := by
    apply Classical.byContradiction
    intro small
    rw [show (page l₀).length=0 by omega,Nat.mul_zero] at d
    omega
  have pp:=cast_le (K:=K) pos
  have x : 0<((page l₀).length:K) := by grind
  have y := cast_le (K:=K) (sm.rate _ ml i j)
  rw [Semiring.natCast_mul,Semiring.natCast_mul (n*n)] at y
  apply cancel x
  unfold loading visits
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  exact y

theorem Sample.loads (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (i j:V) (test:Quad V×I→K)
    (bound:∀l∈D₀,present page i j l→test l≤loading K (page l) i j)
    (zero :∀l∈D₀,¬present page i j l→test l≤0) :
    tot D₀ test≤((part D₀ (present page i j)).length:K)*((n*n:Nat):K) := by
  have aux : ∀L⊆D₀,tot L test≤((part L (present page i j)).length:K)*((n*n:Nat):K) := by
    intro L
    induction L with
    | nil=>intro;rw [tn];simp only [part,List.filter_nil,List.length_nil,Semiring.natCast_zero]
           grind
    | cons l L ih=>
      intro sub
      have hy:=ih (fun _ t=>sub (List.mem_cons_of_mem _ t))
      have ml:=sub List.mem_cons_self
      rw [tc]
      by_cases seen:present page i j l
      · have le:=Std.le_trans (bound _ ml seen) (sm.pair ml i j)
        rw [show part (l::L) (present page i j)=l::(part L (present page i j))
            by simp [part,seen],List.length_cons,Semiring.natCast_succ]
        grind
      have lo:=zero _ ml seen
      rw [show part (l::L) (present page i j)=part L (present page i j) by simp [part,seen]]
      grind
  exact aux _ (fun _ m=>m)

/-- A pair contributes the product of its two attendance counts
divided by the row count. This is sixteen times the row-weighted
second moment of the pooled, uniformly chosen endpoint. -/
theorem Sample.second (sm:Sample E P U B x y Z h δ A G N n k m M badge D₀ page)
    (bx:∀i∈E,Box (A:K) (x i)) (ie:i∈E) (je:j∈E) (pd:0<δ)
    (gap:1≤(u:K)*rad (x j-x i)) (small:2*(2+8*(A:K)*(u:K))*(flap A:K)*δ≤1) :
    rad (x j-x i)*tot D₀ (fun l=>loading K (page l) i j)≤
      (1+2*(A:K))*((strips A (flap A)*(9*M):Nat):K)*((n*n:Nat):K) := by
  have b:=sm.loads i j (fun l=>loading K (page l) i j) (fun _ _ _=>Std.le_refl _)
    (fun _ _ h=>by rw [loading_vanish h];exact Std.le_refl _)
  have c:=sm.compensated bx ie je pd gap small
  have a:=OrderedRing.mul_le_mul_of_nonneg_left b (mag_nonneg (x j-x i))
  have nx:=cast_le (K:=K) (Nat.zero_le (n*n))
  rw [Semiring.natCast_zero] at nx
  rw [←Semiring.mul_assoc] at a
  exact Std.le_trans a (OrderedRing.mul_le_mul_of_nonneg_right c nx)

/-- The cutoff needed to control small angular intervals can be
set before the parent, the candidate failures, or the grid. -/
theorem sparse_pages (law:Array101.Abel.NoCode V K) (cg:Array101.Hol.Physical.Cages V K)
    (bar:Array101.Hol.Physical.Barrier V K) (cp:Supremum K) (A n Q:Nat) (o:Role) :
    ∃m₀:Nat,0<m₀ ∧ ∃ε:K,0<ε ∧
    ∀{E:List V} {P U B:List (Quad V)} {x y:V→K} {Z:Quad V→K×K}
      {h:Quad V→K} {δ:K} {G N k m M:Nat} {I:Type} {badge:Quad V→I}
      {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)},
    m₀≤m→Sample E P U B x y Z h δ A G N n k m M badge D₀ page→
    ∀l∈D₀,∀v:K,Q*count (page l) (fun e=>Box ε (x (name o e)-v))<(page l).length := by
  obtain ⟨J,j,ε,p,no⟩:=Motion.solo_rare law cg bar cp (A:K) (n*n) Q o
  refine ⟨J*J,Nat.mul_pos j j,ε,p,?_⟩
  intro E P U B x y Z h δ G N k m M I badge D₀ page cut sm l ml
  have raw:=sm.geometry _ ml
  have bound:=(Array101.Hol.Physical.sides raw.gr).2.2
  obtain ⟨a,b⟩:=sm.dense _ ml
  have ge:J≤(support E (page l)).length := by
    rw [Nat.pow_two] at bound
    have := Nat.le_trans cut (Nat.le_trans b bound)
    apply Classical.byContradiction
    intro small
    exact Nat.not_lt_of_ge this (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
  exact no ge (by rw [Nat.pow_two];exact Nat.le_of_lt a) raw

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Sample.first
#print axioms Aperture101.Burst.Meter.Sample.second
#print axioms Aperture101.Burst.Meter.sparse_pages
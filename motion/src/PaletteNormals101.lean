import PaletteSieve101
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

theorem Checkpoint.failed (no:¬Checkpoint s G₁ η) :
    ∃q:Fin m→K,(∀i∈s,Box η (dot (G₁ i) q)) ∧
      (∀j,Box 1 (q j)) ∧ ∃j,rad (q j)=1 := by
  have seed:∃v:Fin m→K,(∀i∈s,Box η (dot (G₁ i) v)) ∧ ∃j,¬Box 1 (v j) := by
    apply Classical.byContradiction
    intro h
    exact no (fun w a j=>Classical.byContradiction (fun b=>h ⟨w,a,_,b⟩))
  obtain ⟨v,a,j,h⟩:=seed
  obtain ⟨u,_,high⟩:=Radar.high (List.ne_nil_of_mem (List.mem_finRange j)) (fun z=>rad (v z))
  have lt:1<rad (v u) :=
    Std.lt_of_lt_of_le (Std.not_le.mp (fun e=>h ((rad_box _ _).mp e))) (high j (List.mem_finRange _))
  obtain ⟨c,p,c₁⟩:=Aperture101.scale_down (show (0:K)<rad (v u) by grind) (show (0:K)<1 by grind)
  have id:rad c=c:=by unfold rad;grind
  have cl:c≤1:=by
    have:=OrderedRing.mul_lt_mul_of_pos_left lt p
    grind
  refine ⟨fun j=>c*v j,?_,?_,u,?_⟩
  · intro i mi
    have eq:=dot_linear (G₁ i) (fun _=>0) v c
    have z:=dot_linear (G₁ i) (fun _=>0) (fun _=>0) 1
    simp only [show ∀x:K,0+x=x by grind,Semiring.one_mul] at eq z
    have b:=Box.prod (show Box 1 c by unfold Box;grind) (a i mi)
    unfold Box at b ⊢
    grind
  · intro j
    rw [←rad_box,mag_mul,id,←c₁]
    exact OrderedRing.mul_le_mul_of_nonneg_left (high _ (List.mem_finRange _)) (Std.le_of_lt p)
  rw [mag_mul,id,c₁]

/-- 1, x, normalized y, then the extra preassigned columns. -/
def leadIn (a:K) (b:Fin m→K) : Fin (m+1)→K := Fin.cases a b
def trio (a b c:K) (v:Fin m→K) : Fin (m+3)→K :=
  leadIn a (leadIn b (leadIn c v))
def facade (x Y:V→K) (G₁:V→Fin m→K) (i:V) : Fin (m+3)→K := trio 1 (x i) (Y i) (G₁ i)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem leadIn_dot (a b:K) (q v:Fin m→K) :
    dot (leadIn a q) (leadIn b v) = a*b + dot q v := by
  rw [dot,List.finRange_succ,tc]
  simp only [tot,leadIn,Fin.cases_zero,Fin.cases_succ,List.map_map,Function.comp_def,dot]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [Field K] in
theorem leadIn_eta (v:Fin (m+1)→K) :
    ∃a,∃q:Fin m→K,v=leadIn a q := by
  refine ⟨v 0,fun j=>v j.succ,?_⟩
  funext j
  cases j using Fin.cases <;> simp [leadIn]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem facade_dot (x Y:V→K) (G₁:V→Fin m→K) (i:V) (a b c:K) (v:Fin m→K) :
    dot (facade x Y G₁ i) (trio a b c v) = a+b*x i+c*Y i+dot (G₁ i) v := by
  simp only [facade,trio,leadIn_dot]
  grind only

theorem dot_small {v w:Fin m→K} (a:∀j,Box R (v j)) (b:∀j,Box ε (w j)) :
    Box ((m:K)*(R*ε)) (dot v w) := by
  have key : ∀l:List (Fin m), Box ((l.length:K)*(R*ε)) (tot l fun i=>v i*w i) := by
    intro l
    induction l with
    | nil=>rw [tn,List.length_nil,Semiring.natCast_zero];unfold Box;grind
    | cons i l ih=>
      rw [tc,List.length_cons,Semiring.natCast_succ]
      have t:=Box.prod (a i) (b i)
      unfold Box at t ih ⊢
      grind
  simpa only [List.length_finRange,dot] using key (List.finRange m)

theorem failures (g:Gauge s t x y Z R d₀ Y w) (b:∀i∈s,∀j,Box β (G₁ i j))
    (ep:γ<1) (small:ballotBox R (η+(m:K)*(β*γ))<1)
    (bad:¬Checkpoint s (facade x Y G₁) η) :
    ∃a b c:K, ∃v:Fin m→K,
      Box 1 a ∧ Box 1 b ∧ Box 1 c ∧ (∀j,Box 1 (v j)) ∧
        (∃j,γ<rad (v j)) ∧ ∀i∈s,Box η (a+b*x i+c*Y i+dot (G₁ i) v) := by
  obtain ⟨q,bound,both,one⟩:=Checkpoint.failed bad
  obtain ⟨a,u,rfl⟩:=leadIn_eta q
  obtain ⟨a',u,rfl⟩:=leadIn_eta u
  obtain ⟨a'',v,rfl⟩:=leadIn_eta u
  change ∀i∈s,Box η (dot _ (trio a a' a'' v)) at bound
  simp only [facade_dot] at bound
  simp only [Fin.forall_fin_succ,Fin.exists_fin_succ,leadIn,Fin.cases_zero,Fin.cases_succ]
    at both one
  refine ⟨a,a',a'',v,both.1,both.2.1,both.2.2.1,both.2.2.2,?_,bound⟩
  apply Classical.byContradiction
  intro no
  have tv (j:Fin m):rad (v j)≤γ:=Std.not_lt.mp (fun y=>no ⟨j,y⟩)
  have fine:=g.basic a a' a'' (η+(m:K)*(β*γ)) (by
    intro i mi
    have hit:=bound i mi
    have near:=dot_small (b i mi) (fun j=>(rad_box _ _).mp (tv j))
    unfold Box at hit near ⊢
    grind only)
  rw [←rad_box,←rad_box,←rad_box] at fine
  rcases one with p|p|p|⟨j,p⟩
  · exact (Std.ne_of_lt (Std.lt_of_le_of_lt fine.1 small)) p
  · exact (Std.ne_of_lt (Std.lt_of_le_of_lt fine.2.1 small)) p
  · exact (Std.ne_of_lt (Std.lt_of_le_of_lt fine.2.2 small)) p
  exact (Std.ne_of_lt (Std.lt_of_le_of_lt (tv j) ep)) p

/-- Uniform hyperplane test at all labelled incidences of a tile.
The optional array G₂ varies with the row, unlike the columns used
in the child's rank test: this also allows a single motion feature
at the local row slope instead of at the child's central slope. -/
def Oblique (x:V→K) (card:List (Quad V)) (G₂:Quad V→V→Fin m→K) (γ ξ:K) : Prop :=
  ∃a b:K,∃v:Fin m→K, Box 2 a ∧ Box 2 b ∧ (∀j,Box 1 (v j)) ∧
    (∃j,γ<rad (v j)) ∧ ∀e∈card,∀i:V,attends e i→Box ξ (a+b*x i+dot (G₂ e i) v)

theorem Deck.oblique {l:Quad V×Piece V}
    (q:Deck s E t P U B x y Z h δ A G N n k m M H₀ r event bb deck card)
    (ml:l∈deck) (g:Gauge l.2.1 l.2.2 x y Z (A:K) d₀ Y w)
    (J₁:V→Fin W→K) (J₂:Quad V→V→Fin W→K)
    (small:ballotBox (A:K) (η+(W:K)*(β*γ))<1) (ep:γ<1)
    (b:∀i∈l.2.1,∀j,Box β (J₁ i j))
    (swap:∀e∈card l,∀i:V,attends e i→∀j,Box ξ (J₂ e i j-J₁ i j))
    (bad:¬Checkpoint l.2.1 (facade x Y J₁) η) :
    Oblique x (card l) J₂ γ (η+8*((A:K)+1)*((A:K)+1)*δ+(W:K)*ξ) := by
  obtain ⟨a,b,c,v,pa,pb,pc,pv,ps,low⟩:=failures g b ep small bad
  have a₁:=(q.tags l ml).2
  obtain ⟨f,mf⟩:=List.exists_mem_of_length_pos a₁.extra
  obtain ⟨s₁,s₂⟩:=g.bounded _ (a₁.inside mf)
  refine ⟨a+c*(w f).2,b+c*(w f).1,v,?_,?_,pv,ps,?_⟩
  · have u:=Box.prod pc s₂
    unfold Box at u pa ⊢
    grind only
  · have u:=Box.prod pc s₁
    unfold Box at u pb ⊢
    grind only
  intro e me i present
  have j:=incident_mem g.raw.gr (a₁.inside me) present
  have orig:=low i j
  have y:=Box.prod pc (((q.flat l ml g).2 f mf).2 i
    (mem.mpr ⟨a₁.labels j,e,me,present⟩))
  have shift:=dot_small (swap _ me _ present) pv
  have trans:dot (fun j=>J₂ e i j-J₁ i j) v = dot (J₂ e i) v-dot (J₁ i) v := by
    have symm (x y:Fin W→K) : dot x y=dot y x := by
      unfold dot
      exact congrArg _ (show (fun i=>x i*y i)=(fun i=>y i*x i) by funext z;grind only)
    have g:=dot_linear v (J₂ e i) (J₁ i) (0-1)
    rw [symm,symm (J₂ e i),symm (J₁ i)]
    rw [show (fun j=>J₂ e i j-J₁ i j)=(fun j=>J₂ e i j+(0-1)*J₁ i j) by funext j;grind only]
    grind only
  rw [trans] at shift
  unfold Box at shift orig y ⊢
  unfold Radar.val at y
  grind only

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Checkpoint.failed
#print axioms Aperture101.Burst.Meter.failures
#print axioms Aperture101.Burst.Meter.Deck.oblique
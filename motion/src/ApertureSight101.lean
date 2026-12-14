import ApertureBastion101
/- The chosen marked germ avoids every projective velocity and radial field defined over the pivot field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

def NoField (T:K→Prop) (x y:Role→K) (P:Role→Jet K):Prop:=
   ∀u v a b c d f g:K,T u→T v→T a→T b→T c→T d→T f→T g→
   Array101.Pearl.live u v a b c d f g→
   trace P x y u v a b c d f g .A→trace P x y u v a b c d f g .B→False

def NoCentre (T:K→Prop) (x y:Role→K) (P:Role→Jet K):Prop:=
   ∀c u v:K,T c→T u→T v→(c≠0 ∨ u≠0 ∨ v≠0)→
   (∀i:Role,i≠.D→(P i).dy*(c*x i+u)=(P i).dx*(c*y i+v))→False

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem survive {v:Cloud A K} (h:v≠0):A.p (fun n=>rep A v n≠0):=
  (diff_iff A (rep A v) (fun _=>0)).mp (by rw [rep_eq];exact h)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem survive_field {u v a b c d f g:Cloud A K}
    (h:Array101.Pearl.live u v a b c d f g) :
    A.p (fun n=>Array101.Pearl.live (rep A u n) (rep A v n) (rep A a n) (rep A b n)
      (rep A c n) (rep A d n) (rep A f n) (rep A g n)):=by
  unfold Array101.Pearl.live at *
  rcases h with e|e|e|e|e|e|e|e <;> exact A.more (survive e) (fun _ t=>by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trace_at {u v a b c d f g:Cloud A K}
    (h:trace (collate A M E k) (freeze A M E k) (north A M E k) u v a b c d f g i'):
    A.p (fun n=>trace (M n).j (M n).x (M n).y
      (rep A u n) (rep A v n) (rep A a n) (rep A b n) (rep A c n) (rep A d n)
      (rep A f n) (rep A g n) (pick k i' (E n))) :=by
  let X n:=(M n).x (pick k i' (E n))
  let Y n:=(M n).y (pick k i' (E n))
  let P n:=(M n).j (pick k i' (E n))
  exact A.both
    ((agree_iff A (fun n=>(P n).dx) (fun n=>xfield (rep A u n) (rep A a n)
      (rep A b n) (rep A f n) (rep A g n) (X n) (Y n))).mp (by
        change _=xfield (mk A (rep A u)) (mk A (rep A a)) (mk A (rep A b))
          (mk A (rep A f)) (mk A (rep A g)) (mk A X) (mk A Y)
        simp only [rep_eq];exact h.1))
    ((agree_iff A (fun n=>(P n).dy) (fun n=>yfield (rep A v n) (rep A c n)
      (rep A d n) (rep A f n) (rep A g n) (X n) (Y n))).mp (by
        change _=yfield (mk A (rep A v)) (mk A (rep A c)) (mk A (rep A d))
          (mk A (rep A f)) (mk A (rep A g)) (mk A X) (mk A Y)
        simp only [rep_eq];exact h.2))

theorem away_field (A:Ultra) (h:∀n,Drawn cp k D n R (M n) (E n)) :
    NoField (storage A cp M k) (freeze A M E k) (north A M E k) (collate A M E k):=by
  intro u v a b c d f g hu hv ha hb hc hd hf hg z p q
  apply no_wire (A:=A) h (G:=[u,v,a,b,c,d,f,g]) (by simp [hu,hv,ha,hb,hc,hd,hf,hg])
  refine A.more (A.both (survive_field z) (A.both (trace_at p) (trace_at q))) ?_
  intro n r
  exact ⟨r.1,from_two (h n).raw (h n).em ((h n).flex _ (h n).em)
    (i:=.A) (o:=.B) (by intro e;cases e) (by intro e;cases e) (by intro e;cases e) r.2.1 r.2.2⟩

theorem away_centre (A:Ultra) (h:∀n,Drawn cp k D n R (M n) (E n)) :
    NoCentre (storage A cp M k) (freeze A M E k) (north A M E k) (collate A M E k):=by
  intro c u v hc hu hv z p
  apply no_wire (A:=A) h (G:=[c,u,v]) (by simp [hc,hu,hv])
  have q:A.p (fun n=>rep A c n≠0∨rep A u n≠0∨rep A v n≠0):=by
    rcases z with e|e|e <;> exact A.more (survive e) (fun _ t=>by grind)
  let X n i:=(M n).x (pick k i (E n))
  let Y n i:=(M n).y (pick k i (E n))
  let P n i:=(M n).j (pick k i (E n))
  have g:=A.every roster (fun n i=>i≠.D→(P n i).dy*(rep A c n*X n i+rep A u n)=
      (P n i).dx*(rep A c n*Y n i+rep A v n)) (by
    intro i _
    by_cases b:i=.D
    · exact A.all (fun _ t=>(t b).elim)
    refine A.more ((agree_iff A (fun n=>(P n i).dy*(rep A c n*X n i+rep A u n))
      (fun n=>(P n i).dx*(rep A c n*Y n i+rep A v n))).mp ?_) (fun _ u _=>u)
    change (collate A M E k i).dy*(mk A (rep A c)*freeze A M E k i+mk A (rep A u))=
      (collate A M E k i).dx*(mk A (rep A c)*north A M E k i+mk A (rep A v))
    simp only [rep_eq];exact p i b)
  exact A.more (A.both q g) (fun n r=>⟨r.1,fun i=>r.2 i (all_names i)⟩)

end
end Aperture101.Motion

import ApertureSingle101
/- Any dense supply of jets, even with nonconstant anchor angle, is impossible. -/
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

variable {Q:Nat} {o:Role}

def Frequent (V:Type) (R:K) (k J:Nat) :=
  ∀N:Nat,∃v:Snapshot V K,Raw v.s v.t v.x v.y v.z R ∧
    N≤v.s.length ∧ v.s.length^2≤J*v.t.length ∧ Movable k v.t v.x v.z

def registry (k:Nat) (P:K×K→Jet K):Signal K:=fun _ a b c d w=>
  ∃δ:K,ledger k δ (fun _=>P) 0 a b c d w

theorem registry_iff {L:K×K→Jet K}:
    shinesOn (registry k L) n g w' e' ↔
    Flex k e' g (w' e').1 (fun i=>L (g i,(w' e').1*g i+(w' e').2)) := by
  change (∃δ:K,shinesOn (ledger k δ (fun _=>L)) 0 g w' e')↔_
  constructor
  · rintro ⟨δ,q⟩;exact (ledger_iff.mp q).2
  exact fun q=>⟨g (pick k .D e'),ledger_iff.mpr ⟨by have:=tiny_pos K 0;unfold Box;grind,q⟩⟩

theorem read_registry {L:K×K→Jet K}
    (r:Net.Shines t g h w') (a:∀e∈t,shinesOn (registry k L) n g w' e) :
    Movable k t g w' := by
  refine ⟨fun i=>L (g i,h i),?_⟩
  intro e he
  obtain ⟨m,z,j⟩:=registry_iff.mp (a _ he)
  exact ⟨m,z,fun i hi=>by dsimp only; rw [r e he (pick k i e) (chosen _ e)];exact j i hi⟩

theorem launch_open (src:Frequent V R k D) :
    ∃P:K×K→Jet K,∀N,∃d:Snapshot V K,Raw d.s d.t d.x d.y d.z R ∧
      (∀e∈d.t,shinesOn (registry k P) 0 d.x d.z e) ∧
      N≤d.s.length ∧ d.s.length^2≤D*d.t.length := by
  obtain ⟨v,r⟩:=axiomOfChoice (fun n=>src n)
  obtain ⟨J,h⟩:=axiomOfChoice (fun n=>(r n).2.2.2)
  obtain ⟨c,P,hp⟩:=fixed_jets v (fun n=>(r n).1) J
  refine ⟨P,?_⟩
  intro n
  have a:=(r n).1
  let g:=(v n).x
  let b:=fun i=>(v n).y i+c n
  let w:=rise (v n).z (c n)
  have y:=moved a (c n)
  refine ⟨⟨(v n).s,(v n).t,g,b,w⟩,y,?_,(r n).2.1,(r n).2.2.1⟩
  intro e he
  obtain ⟨m,z,p⟩:=h n e he
  apply registry_iff.mpr
  refine ⟨m,z,?_⟩
  intro i hi
  have f:=hp n (pick k i e) (incident_mem a.gr he (chosen _ e))
  have d : (v n).y (pick k i e)+c n=(w e).1*g (pick k i e)+(w e).2:=y.sh e he _ (chosen _ e)
  rw [d] at f
  change Foot (w e).1 m z (g (pick k .D e)) (g (pick k i e)) (P (g (pick k i e),(w e).1*g (pick k i e)+(w e).2))
  rw [f]
  exact p _ hi

theorem unlocked (cp:Supremum K) {P:K×K→Jet K}
    (v:∀Q n d:Nat,∃η:K,0<η ∧ ∀I N:Nat,∃t:List (Quad V),∃g h w X Y Z,
     N<t.length ∧ Spray free R (registry k P) J I t g h w X Y Z ∧
     evasion g w t (spinRole k .D) n d Q η) : Refined V R k J:=by
  intro n q N
  let M:=n+n+q
  obtain ⟨ε,p,l⟩:=v M M M
  obtain ⟨t,g,h,w,X,Y,Z,z,r,a⟩:=l 2 N
  obtain ⟨e,scale,u⟩:=r.normal
  let W:=fun i=>turn (Z i e).1 (Z i e).2 (scale i) (Z i)
  have c(d:Nat)(m:d∈List.range (n+1)):
      free.p (fun i=>clearRow d 5 q t (row5 k (X i) (W i))):=by
    have:=List.mem_range.mp m
    refine open_rows (Z':=W) cp (a.smaller (by unfold M;omega)
      (by unfold M;omega) (by unfold M;omega)) p r.sample u
  obtain ⟨i,⟨s,raw,st,ledger'⟩,ne,good⟩:=Ultra.exists_at (free.both r.native_chart
    (free.both (scale_nz r (by omega) u)
      (free.every (List.range (n+1)) (fun i d=>clearRow d 5 q t (row5 k (X i) (W i))) c)))
  obtain ⟨G,tg⟩:=read_registry raw.sh ledger'
  exact ⟨s,t,X i,shear (Z i e).1 (Z i e).2 (scale i) (X i) (Y i),W i,
    sheared raw _ _ ne,z,st,
    ⟨fun j=>twist (Z i e).1 (scale i) (G j),fun _ h=>twist_flex (tg _ h)⟩,
    fun d m=>good _ (List.mem_range.mpr (by omega))⟩


theorem infrequent (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (b:0<B) : ¬Frequent V (B:K) k D:=by
  intro src
  obtain ⟨L,v⟩:=launch_open src
  have y:Flow V (B:K) D (registry k L):=fun n _=>v n
  obtain ⟨J,_,w⟩:=sunlit law cg bar cp b y
  obtain ⟨h⟩:=from_refined law bar cp (unlocked cp (w (spinRole k .D)))
  exact h.empty

theorem few_jets (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k:Nat):
    ∃N:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s t x y w R→∀U:V→Jet K,
        D*count t (fun e=>Flex k e x (w e).1 U)<s.length^2:=by
  obtain ⟨B,r⟩:=Sundial.arch cp R
  have m:R<((B+1:Nat):K):=by rw [Semiring.natCast_succ];grind
  apply Classical.byContradiction
  intro no
  apply infrequent (k:=k) (D:=D) law cg bar cp (Nat.succ_pos B)
  intro N
  apply Classical.byContradiction
  intro n
  refine no ⟨N,?_⟩
  intro s t x y w p h U
  apply Nat.lt_of_not_ge
  intro j
  let l:=Array101.Hol.select t (fun e=>Flex k e x (w e).1 U)
  have a:=h.restrict (v:=l) List.filter_sublist
  refine n ⟨⟨s,l,x,y,w⟩,⟨a.gr,a.th,a.sh,a.gp,?_⟩,p,j,U,fun _ h=>(select_in h).2⟩
  intro i hi
  have z:=a.bx i hi
  unfold Box at *
  grind

end
end Aperture101.Motion

import ApertureBud101
/- Bounded lists of arbitrary moving coefficients and the corresponding plane probes. -/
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

def cuts3 (m:Nat) (f:Role→ChartCoef K) (k:Nat) (t:List (Quad V)) (x y z:V→K):Prop:=
  (∀i:Role,i≠.D→∃j∈ilist m 3,f i j≠0) ∧
  ∀e∈t,∀i:Role,i≠.D→let a:=pick k i e;script m (f i) [z a,x a,y a]=0

def canopy (t:List (Quad V)) (k:Nat) (x z:V→K) (c d:Quad V→K):Prop:=
  ∀e∈t,∀i:Role,z (pick k i e)=c e*x (pick k i e)+d e

def leans (w:Quad V→K×K) (c d:Quad V→K) (u v a:K) (e:Quad V):Prop:=
  c e=u+v*(w e).1 ∧ d e=v*(w e).2+a

structure Green (V K:Type) where
  s:List V
  t:List (Quad V)
  x:V→K
  y:V→K
  z:V→K
  w:Quad V→K×K
  c:Quad V→K
  d:Quad V→K
  f:Role→ChartCoef K

def Green.hollow (g:Green V K): Board V K:=
  ⟨g.s,g.t,g.x,g.y,g.w,fun _=>⟨0,0,0,0⟩,fun _=>[]⟩

def Green.tape (g:Green V K) (m:Nat):List (K×K):=
  (pairs roster (ilist m 3)).map (fun p=>(g.f p.1 p.2,0))

structure Fruiting (g:Green V K) (R:K) (D k m:Nat):Prop where
  raw:Raw g.s g.t g.x g.y g.w R
  cost:g.s.length^2≤D*g.t.length
  cross:cuts3 m g.f k g.t g.x g.y g.z
  onstar:canopy g.t k g.x g.z g.c g.d

def Abound (V:Type) (R:K) (D k m:Nat):Prop:=
  ∀N Q:Nat,∃g:Green V K,Fruiting g R D k m ∧ N≤g.s.length ∧
    ∀u v w:K,Q*count g.t (leans g.w g.c g.d u v w)<g.t.length

structure Fresh (cp:Supremum K) (D k m n:Nat) (R:K) (g:Green V K) (e:Quad V):Prop
    extends Fruiting g R D k m where
  em:e∈g.t
  fend:∀u∈coffer cp n (g.tape m),∀v∈coffer cp n (g.tape m),∀w∈coffer cp n (g.tape m),
    ¬leans g.w g.c g.d u v w e
  clear:∀d≤n,∀F∈cache cp n,¬barred k g.hollow d (sampleList F n (g.tape m)) e

theorem plant (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (p:Abound V R D k m) (n:Nat) :
    ∃g:Green V K,∃e:Quad V,Fresh cp D k m n R g e:=by
  let r:=pairs (List.range (n+1)) (cache cp n)
  let B:=total (cache cp n)
  let q:=r.length+B*(B*B)+1
  obtain ⟨N,_,h⟩:=rare_row law cg bar cp R D q k n
  obtain ⟨g,s,u,v⟩:=p N q
  let l:=coffer cp n (g.tape m)
  let first:=fun i:Nat×List (Meter (List (K×K)) K)=>
    barred k g.hollow i.1 (sampleList i.2 n (g.tape m))
  let next:=fun i:K×K×K=>leans g.w g.c g.d i.1 i.2.1 i.2.2
  let f:=r.map first ++ (pairs l (pairs l l)).map next
  have z:f.length<q:=by
    have a:l.length≤B:=coffer_size cp n (g.tape m)
    have w:=Nat.mul_le_mul a (Nat.mul_le_mul a a)
    unfold f q
    rw [List.length_append,List.length_map,List.length_map,Net.prod_len l,Net.prod_len l]
    omega
  have pos:0<g.t.length:=Nat.lt_of_le_of_lt (Nat.zero_le _) (v 0 0 0)
  have cheap:∀a∈f,q*count g.t a≤g.t.length:=by
    intro a i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp j
      obtain ⟨d,p₀,c⟩:=List.mem_flatMap.mp hp
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp c
      exact bar_cost (b':=g.hollow) (h s.raw u s.cost d
        (Nat.le_of_lt_succ (List.mem_range.mp p₀))) (sampleList w n (g.tape m))
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp j
    exact Nat.le_of_lt (v p.1 p.2.1 p.2.2)
  obtain ⟨e,a,i⟩:=evade_fee (a:=fun j=>j) f pos z cheap
  exact ⟨g,e,s,a,fun x xp y yp z zp=>i _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(x,y,z),pair_in xp (pair_in yp zp),rfl⟩)),fun d m w wp=>i _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(d,w),pair_in (List.mem_range.mpr (by omega)) wp,rfl⟩))⟩

end
end Aperture101.Motion

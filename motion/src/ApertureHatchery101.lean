import ApertureConverse101
/- Motion sheets and a finite sieve for all candidate projective frames. -/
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


def complies (t:List (Quad V)) (k:Nat) (x u v:V→K) (w:Quad V→K×K) (c d:Quad V→K):Prop:=
  ∀e∈t,∀i:Role,i≠.D→let p:=pick k i e;v p-(w e).1*u p=c e*x p+d e

def behaves (k:Nat) (x y u v:V→K) (p q a b c d i j:K) (e:Quad V):Prop:=
  ∀i':Role,i'≠.D→let r:=pick k i' e;conform p q a b c d i j (x r) (y r) (u r) (v r)

structure Sheet (V K:Type) where
  s:List V
  t:List (Quad V)
  x:V→K
  y:V→K
  u:V→K
  v:V→K
  w:Quad V→K×K
  c:Quad V→K
  d:Quad V→K
  f:Role→ChartCoef K
  g:Role→ChartCoef K

def Sheet.see (g:Sheet V K): Board V K:=
  ⟨g.s,g.t,g.x,g.y,g.w,fun _=>⟨0,0,0,0⟩,fun _=>[]⟩

def Sheet.book (g:Sheet V K) (m:Nat):List (K×K):=
  (pairs roster (ilist m 3)).map (fun p=>(g.f p.1 p.2,g.g p.1 p.2))

structure Printed (g:Sheet V K) (R:K) (D k m:Nat):Prop where
  raw:Raw g.s g.t g.x g.y g.w R
  cost:g.s.length^2≤D*g.t.length
  left:cuts3 m g.f k g.t g.x g.y g.u
  right:cuts3 m g.g k g.t g.x g.y g.v
  star:complies g.t k g.x g.u g.v g.w g.c g.d

def Unstamped (V:Type) (R:K) (D k m:Nat):Prop:=
  ∀N Q:Nat,∃g:Sheet V K,Printed g R D k m ∧ N≤g.s.length ∧
    ∀p q a b c d i j:K,Q*count g.t (behaves k g.x g.y g.u g.v p q a b c d i j)<g.t.length

structure Mint (cp:Supremum K) (D k m n:Nat) (R:K) (g:Sheet V K) (e:Quad V):Prop
    extends Printed g R D k m where
  em:e∈g.t
  fend:∀p∈coffer cp n (g.book m),∀q∈coffer cp n (g.book m),
       ∀a∈coffer cp n (g.book m),∀b∈coffer cp n (g.book m),
       ∀c∈coffer cp n (g.book m),∀d∈coffer cp n (g.book m),
       ∀i∈coffer cp n (g.book m),∀j∈coffer cp n (g.book m),
    ¬behaves k g.x g.y g.u g.v p q a b c d i j e
  clear:∀d≤n,∀F∈cache cp n,¬barred k g.see d (sampleList F n (g.book m)) e

abbrev Square4 (K:Type):=(K×K)×(K×K)
def charge8 (B:Nat):=B*B*(B*B)*(B*B*(B*B))

theorem print_sheet (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (p:Unstamped V R D k m) (n:Nat) :
    ∃g:Sheet V K,∃e:Quad V,Mint cp D k m n R g e:=by
  let r:=pairs (List.range (n+1)) (cache cp n)
  let B:=total (cache cp n)
  let q:=r.length+charge8 B+1
  obtain ⟨N,_,h⟩:=rare_row law cg bar cp R D q k n
  obtain ⟨g,s,u,v⟩:=p N q
  let l:=coffer cp n (g.book m)
  let l₄:=pairs (pairs l l) (pairs l l)
  let first:=fun i:Nat×List (Meter (List (K×K)) K)=>
    barred k g.see i.1 (sampleList i.2 n (g.book m))
  let next:=fun i:Square4 K×Square4 K=>behaves k g.x g.y g.u g.v
    i.1.1.1 i.1.1.2 i.1.2.1 i.1.2.2 i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2
  let f:=r.map first ++ (pairs l₄ l₄).map next
  have z:f.length<q:=by
    have a:l.length≤B:=coffer_size cp n (g.book m)
    have b:=Nat.mul_le_mul a a
    have c:=Nat.mul_le_mul b b
    have w:l₄.length*l₄.length≤charge8 B:=by
      simp only [l₄,Net.prod_len]
      exact Nat.mul_le_mul c c
    unfold f q
    rw [List.length_append,List.length_map,List.length_map,Net.prod_len l₄]
    omega
  have pos:0<g.t.length:=Nat.lt_of_le_of_lt (Nat.zero_le _) (v 0 0 0 0 0 0 0 0)
  have cheap:∀a∈f,q*count g.t a≤g.t.length:=by
    intro a i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp j
      obtain ⟨d,p₀,c⟩:=List.mem_flatMap.mp hp
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp c
      exact bar_cost (b':=g.see) (h s.raw u s.cost d
        (Nat.le_of_lt_succ (List.mem_range.mp p₀))) (sampleList w n (g.book m))
    obtain ⟨⟨⟨⟨p,q⟩,a,b⟩,⟨c,d⟩,α,β⟩,_,rfl⟩:=List.mem_map.mp j
    exact Nat.le_of_lt (v p q a b c d α β)
  obtain ⟨e,a,i⟩:=evade_fee (a:=fun j=>j) f pos z cheap
  refine ⟨g,e,s,a,?_,fun d m w wp=>i _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(d,w),pair_in (List.mem_range.mpr (by omega)) wp,rfl⟩))⟩
  intro p p₀ q q₀ a a₀ b b₀ c c₀ d d₀ r r₀ t t₀
  exact i _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(((p,q),a,b),(c,d),r,t),pair_in (pair_in (pair_in p₀ q₀) (pair_in a₀ b₀))
      (pair_in (pair_in c₀ d₀) (pair_in r₀ t₀)),rfl⟩))

end
end Aperture101.Motion

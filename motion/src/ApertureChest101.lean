import ApertureVault101
import PearlRadial101
/- Store all six coordinates of each of the bounded pivots, then select outside every finite blacklist. -/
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

def Board.entry (b:Board V K) (k:Nat) (i:Role) (e:Quad V):List (K×K):=
  let z:=pick k i e
  [(b.x z,b.y z),((b.j z).dx,(b.j z).dy),((b.j z).ax,(b.j z).ay)]

def Board.tape (b:Board V K) (k:Nat) := roster.flatMap (fun i=>(b.piv i).flatMap (b.entry k i))

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Board.register (b:Board V K) (k:Nat) (i:Role) {e:Quad V} (h:e∈b.piv i):
    b.entry k i e ⊆ b.tape k:=fun _ p=>
      List.mem_flatMap.mpr ⟨i,all_names i,List.mem_flatMap.mpr ⟨e,h,p⟩⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Ready.tape_size (h:Ready b' k R D) : (b'.tape k).length≤576:=by
  have z (i:Role) (r:List (Quad V)): (r.flatMap (b'.entry k i)).length=3*r.length:=by
    induction r with
    | nil => rfl
    | cons e r ih=>rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (b'.entry k i e).length=3 from rfl];omega
  have w (r:List Role):
      (r.flatMap (fun i=>(b'.piv i).flatMap (b'.entry k i))).length≤144*r.length:=by
    induction r with
    | nil=>exact .refl
    | cons i r ih=>rw [List.flatMap_cons,List.length_append,z i,List.length_cons]
                   have p:=h.net.paid i
                   omega
  exact w roster

def tripwire (k:Nat) (b:Board V K) :List K→Quad V→Prop
 | [u,v,a,h,c,d,f,g],e=>Array101.Pearl.live u v a h c d f g ∧ Array101.Pearl.tangent k b.x b.y b.w u v a h c d f g e
 | [c,u,v],e=>(c≠0 ∨ u≠0 ∨ v≠0) ∧ Array101.Pearl.bad k b.x b.y b.j c u v e
 | _,_=>False

theorem wire_cost (law:NoCode V K) (bar:Barrier V K) (cp:Supremum K) (R:K) (D q k:Nat):
    ∃N:Nat,∀b:Board V K,Ready b k R D→N<b.s.length→
      ∀l:List K,q*count b.t (tripwire k b l)≤b.t.length:=by
  obtain ⟨N₁,_,a⟩:=Array101.Pearl.tangents V R D q k
  obtain ⟨N₂,_,b⟩:=Array101.Pearl.radial law bar cp R D q k
  refine ⟨N₁+N₂,?_⟩
  intro B h z l
  by_cases r:∃e∈B.t,tripwire k B l e
  · obtain ⟨e,_,p⟩:=r
    unfold tripwire at p
    split at p
    · rename_i u v a₁ b₁ c d f g
      exact Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _
        (fun _ _ t=>t.2))) (a h.raw h.cost (by omega) u v a₁ b₁ c d f g p.1)
    · rename_i c u v
      exact Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _
        (fun _ _ t=>t.2))) (b h.raw h.cost (by omega) h.flex c u v p.1)
    exact p.elim
  rw [count_zero (fun e m x=>r ⟨e,m,x⟩),Nat.mul_zero];exact Nat.zero_le _

def barred (k:Nat) (b:Board V K) (d:Nat) (l:List K) (e:Quad V):Prop:=
  ∃f:ChartCoef K,(ilist d 5).map f=l ∧ (∃i∈ilist d 5,f i≠0) ∧ script d f (row5 k b.x b.w e)=0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bar_cost (h:clearRow d' 5 q b'.t (row5 k b'.x b'.w)) (l:List K) :
    q*count b'.t (barred k b' d' l)≤b'.t.length:=by
  by_cases r:∃e∈b'.t,barred k b' d' l e
  · obtain ⟨e,_,f,rfl,p,_⟩:=r
    apply Nat.le_trans _ (Nat.le_of_lt (h f p))
    apply Nat.mul_le_mul_left
    apply count_mono
    rintro e _ ⟨g,u,_,a⟩
    have c:=script_zero (n:=d') (l:=row5 k b'.x b'.w e) (f:=fun i=>g i-f i)
      (fun i m=>by rw [List.map_eq_map_iff.mp u i m];grind)
    rw [script_sub,a] at c; grind
  rw [count_zero (fun e m x=>r ⟨e,m,x⟩),Nat.mul_zero];exact Nat.zero_le _

structure Drawn (cp:Supremum K) (k D n:Nat) (R:K) (b:Board V K) (e:Quad V):Prop
    extends Ready b k R D where
  em:e∈b.t
  fend:∀F∈cache cp n,¬tripwire k b (sampleList F n (b.tape k)) e
  clear:∀d≤n,∀F∈cache cp n,¬barred k b d (sampleList F n (b.tape k)) e

theorem draw (law:NoCode V K) (bar:Barrier V K) (cp:Supremum K) (g:Refined V R k J) (n:Nat):
    ∃b:Board V K,∃e:Quad V,Drawn cp k (bound J) n R b e:=by
  let r:=pairs (List.range (n+1)) (cache cp n)
  let q:=r.length+1
  obtain ⟨N,h⟩:=wire_cost law bar cp R (bound J) (2*q) k
  obtain ⟨B,u,z,c⟩:=carve g n N (2*q)
  let bad (p:Nat×List (Meter (List (K×K)) K)) (e:Quad V):=
    tripwire k B (sampleList p.2 n (B.tape k)) e ∨ barred k B p.1 (sampleList p.2 n (B.tape k)) e
  have cheap (i) (p:i∈r): q*count B.t (bad i)≤B.t.length:=by
    obtain ⟨d,a,m⟩:=List.mem_flatMap.mp p
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp m
    let l:=sampleList w n (B.tape k)
    have f:=h B u z l
    have y:=bar_cost (b':=B) (c d (Nat.le_of_lt_succ (List.mem_range.mp a))) l
    have w:=Nat.mul_le_mul_left q (add_fee (t:=B.t) (p:=bad (d,w))
      (f:=tripwire k B l) (g:=barred k B d l) (fun _ _ h=>h))
    rw [Nat.mul_add] at w
    rw [Nat.mul_assoc] at f y
    omega
  have p:0<B.t.length:=Nat.pos_of_ne_zero (fun a=>by
    have h:=u.cost; rw [a,Nat.mul_zero] at h; exact Nat.not_le_of_gt
      (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) z)) h)
  obtain ⟨e,m,b⟩:=evade_fee r p (Nat.lt_succ_self _) cheap
  exact ⟨B,e,u,m,fun w a x=>b (0,w) (pair_in (List.mem_range.mpr (by omega)) a) (.inl x),
    fun d t w a x=>b (d,w) (pair_in (List.mem_range.mpr (by omega)) a) (.inr x)⟩

end
end Aperture101.Motion

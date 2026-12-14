import ApertureSummit101
/- Rows only obey the motion equations to a vanishing tolerance; recover the exact compatibility at the limit. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)
structure Mist (A:Album V K) (R:K) (J H:Nat) (ε:K):Prop where
  big:∀n,n<(A.s n).length
  raw:∀n,Raw (A.s n) (A.t n) (A.x n) (A.y n) (A.w n) R
  strong:∀n,Strong (A.s n) (A.t n) J
  height:∀n,Height (A.s n) (A.t n) (A.x n) (A.y n) (A.w n)
  small:∀n,∀i∈A.s n,Box 1 (A.u n i) ∧ Box 1 (A.v n i)
  rate:∀n,Near (A.t n) (A.x n) (A.u n) (A.v n) (A.w n) (A.z n) (tiny K n)
  pos:∀n,Array101.Reed.bounded (A.t n) (A.w n) R
  vel:∀n,Array101.Reed.bounded (A.t n) (A.z n) R
  away:∀n,Distant (A.s n) (A.x n) (A.y n) (A.u n) (A.v n) H ε
namespace Mist

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem visits (h:Mist A R J H ε) (m:Seen free A.t e) (i:Role):Seen free A.s (atSlot i e):=
  free.more m (fun n v=>designate (h.raw n).gr i _ v)

theorem label (h:Mist A R J H ε) (cp:Supremum K) (m:Seen free A.s p):
    Follows free (fun n=>A.x n (p n)) (A.pt p).x ∧
    Follows free (fun n=>A.y n (p n)) (A.pt p).y ∧
    Follows free (fun n=>A.u n (p n)) (A.pt p).u ∧
    Follows free (fun n=>A.v n (p n)) (A.pt p).v:=
  ⟨reads cp (free.more m (fun n a=>(h.raw n).bx _ a)),
    reads cp (free.more m (fun n a=>(h.height n).small _ a)),
    reads cp (free.more m (fun n a=>(h.small n _ a).1)),
    reads cp (free.more m (fun n a=>(h.small n _ a).2))⟩

theorem edge (h:Mist A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Follows free (fun n=>(A.w n (e n)).1) (A.az e) ∧
    Follows free (fun n=>(A.w n (e n)).2) (A.bz e) ∧
    Follows free (fun n=>(A.z n (e n)).1) (A.cz e) ∧
    Follows free (fun n=>(A.z n (e n)).2) (A.dz e):=
  ⟨reads cp (free.more m (fun n a=>(h.pos n _ a).1)),
    reads cp (free.more m (fun n a=>(h.pos n _ a).2)),
    reads cp (free.more m (fun n a=>(h.vel n _ a).1)),
    reads cp (free.more m (fun n a=>(h.vel n _ a).2))⟩

theorem ray (h:Mist A R J H ε) (cp:Supremum K) (m:Seen free A.t e) (i:Role):
    (A.hit i e).y=A.az e*(A.hit i e).x+A.bz e ∧
    (A.hit i e).v-A.az e*(A.hit i e).u=A.cz e*(A.hit i e).x+A.dz e:=by
  obtain ⟨x,y,u,v⟩:=h.label cp (h.visits m i)
  obtain ⟨a,b,c,d⟩:=h.edge cp m
  have g: Follows free (fun n=>A.v n (atSlot i e n)-(A.w n (e n)).1*A.u n (atSlot i e n)-
      ((A.z n (e n)).1*A.x n (atSlot i e n)+(A.z n (e n)).2)) 0:=by
    intro δ dp
    obtain ⟨N,t⟩:=tiny_after cp dp
    exact free.more (free.both m (free.tails (show ∃M:Nat,∀j:Nat,M≤j→N≤j from ⟨N,fun _ t=>t⟩))) (fun n p=>by
      have j:=(h.rate n _ p.1 i).widen (Std.le_of_lt (t _ p.2))
      rw [show ∀v:K,v-0=v from by intro;grind]
      exact j)
  have r:=same_limit ((v.sub (a.prod u)).sub (follows_add (c.prod x) d)) g rfl
  refine ⟨same_limit y (follows_add (a.prod x) b) ((agree_iff ..).mpr
    (free.more m (fun n l=>(h.raw n).sh _ l _ (chosen i _)))),?_⟩
  unfold Album.hit
  grind only

theorem ray5 (h:Mist A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>row5 0 (A.x n) (A.w n) (e n)) (A.base5 e):=by
  obtain ⟨a,b,_⟩:=h.edge cp m
  have y (i:Role):= (h.label cp (h.visits m i)).1
  exact .cons (y .C) (.cons (y .B) (.cons (y .A) (.cons a (.cons b .nil))))

theorem ray4 (h:Mist A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>[(A.z n (e n)).1,(A.z n (e n)).2,
      (A.w n (e n)).1,(A.w n (e n)).2]) (A.base4 e):=by
  obtain ⟨a,b,c,d⟩:=h.edge cp m
  exact .cons c (.cons d (.cons a (.cons b .nil)))

end Mist

end Ridge
end
end Aperture101.Motion

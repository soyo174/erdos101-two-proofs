import ApertureLightning101
import ReedElevate101
/- Real limits in normalized moving arrays; no transfer of the no-five axiom to the limiting points. -/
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

structure Album (V K:Type) where
  s:Nat→List V
  t:Nat→List (Quad V)
  x:Nat→V→K
  y:Nat→V→K
  u:Nat→V→K
  v:Nat→V→K
  w:Nat→Quad V→K×K
  z:Nat→Quad V→K×K

structure Clear (A:Album V K) (R:K) (J H:Nat) (ε:K):Prop where
  big:∀n,n<(A.s n).length
  raw:∀n,Raw (A.s n) (A.t n) (A.x n) (A.y n) (A.w n) R
  strong:∀n,Strong (A.s n) (A.t n) J
  height:∀n,Height (A.s n) (A.t n) (A.x n) (A.y n) (A.w n)
  small:∀n,∀i∈A.s n,Box 1 (A.u n i) ∧ Box 1 (A.v n i)
  rate:∀n,compatible (A.t n) (A.x n) (A.u n) (A.v n) (A.w n) (A.z n)
  pos:∀n,Array101.Reed.bounded (A.t n) (A.w n) R
  vel:∀n,Array101.Reed.bounded (A.t n) (A.z n) R
  away:∀n,Distant (A.s n) (A.x n) (A.y n) (A.u n) (A.v n) H ε

def read (X:Nat→K):K:=if h:∃x,Follows free X x then choose h else 0

theorem reads (cp:Supremum K) {X:Nat→K} (e:free.p (fun n=>Box R (X n))):
    Follows free X (read X):=by
  have p:=Germ.bounded cp e
  rw [read,dif_pos p]
  exact choose_spec p

theorem read_irrel {X Y:Nat→K} (eq:free.p (fun n=>X n=Y n)):read X=read Y:=by
  have f:∀x,Follows free X x↔Follows free Y x:=fun x=>by
    constructor
    · intro a d dp
      exact free.more (free.both eq (a d dp)) (fun n h=>by rw [←h.1];exact h.2)
    intro a d dp
    exact free.more (free.both eq (a d dp)) (fun n h=>by rw [h.1];exact h.2)
  unfold read
  split <;> split
  · apply same_limit (choose_spec ‹∃x,Follows free X x›)
      (choose_spec ‹∃x,Follows free Y x›) ((agree_iff ..).mpr eq)
  · rename_i m v
    exact False.elim (v ⟨_,(f _).mp (choose_spec m)⟩)
  · rename_i m v
    exact False.elim (m ⟨_,(f _).mpr (choose_spec v)⟩)
  rfl

inductive Aligned : (Nat→List K)→List K→Prop
| nil : Aligned (fun _=>[]) []
| cons {P:Nat→K} {L:Nat→List K} {x:K} {l:List K} :
    Follows free P x→Aligned L l→Aligned (fun n=>P n::L n) (x::l)

theorem Aligned.scripted {Z:Nat→List K} {G:Nat→ChartCoef K}
    (a:Aligned Z l) (h:∀i∈ilist n l.length,Follows free (fun m=>G m i) (F i)):
    Follows free (fun m=>script n (G m) (Z m)) (script n F l):=by
  induction a generalizing F G with
  | nil=>exact h [] (by simp [ilist])
  | cons p _ ih=>
    simp only [script]
    refine stripe_limit ?_ p
    intro j e
    exact ih (G:=fun m v=>G m (j::v)) (F:=fun v=>F (j::v)) (fun k m=>h _ (i_cons e m))

def atSlot (i:Role) (e:Nat→Quad V):Nat→V:=fun n=>name i (e n)

namespace Album
variable (A:Album V K)
def pay (n:Nat):Nat:=(A.s n).length^2
def pt (p:Nat→V):Target K:=⟨read (fun n=>A.x n (p n)),read (fun n=>A.y n (p n)),
  read (fun n=>A.u n (p n)),read (fun n=>A.v n (p n))⟩
def az (e:Nat→Quad V):K:=read (fun n=>(A.w n (e n)).1)
def bz (e:Nat→Quad V):K:=read (fun n=>(A.w n (e n)).2)
def cz (e:Nat→Quad V):K:=read (fun n=>(A.z n (e n)).1)
def dz (e:Nat→Quad V):K:=read (fun n=>(A.z n (e n)).2)
def hit (i:Role) (e:Nat→Quad V):Target K:=A.pt (atSlot i e)
def base5 (e:Nat→Quad V):List K:=[(A.hit .C e).x,(A.hit .B e).x,(A.hit .A e).x,A.az e,A.bz e]
def base4 (e:Nat→Quad V):List K:=[A.cz e,A.dz e,A.az e,A.bz e]

theorem pt_eq (u:free.p (fun n=>p n=q n)):A.pt p=A.pt q:=by
  unfold pt
  congr 1 <;> apply read_irrel <;> exact free.more u (by intro n h;rw [h])

end Album

variable {A:Album V K}

namespace Clear

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem visits (h:Clear A R J H ε) (m:Seen free A.t e) (i:Role):Seen free A.s (atSlot i e):=
  free.more m (fun n v=>designate (h.raw n).gr i _ v)

theorem label (h:Clear A R J H ε) (cp:Supremum K) (m:Seen free A.s p):
    Follows free (fun n=>A.x n (p n)) (A.pt p).x ∧
    Follows free (fun n=>A.y n (p n)) (A.pt p).y ∧
    Follows free (fun n=>A.u n (p n)) (A.pt p).u ∧
    Follows free (fun n=>A.v n (p n)) (A.pt p).v:=
  ⟨reads cp (free.more m (fun n a=>(h.raw n).bx _ a)),
    reads cp (free.more m (fun n a=>(h.height n).small _ a)),
    reads cp (free.more m (fun n a=>(h.small n _ a).1)),
    reads cp (free.more m (fun n a=>(h.small n _ a).2))⟩

theorem edge (h:Clear A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Follows free (fun n=>(A.w n (e n)).1) (A.az e) ∧
    Follows free (fun n=>(A.w n (e n)).2) (A.bz e) ∧
    Follows free (fun n=>(A.z n (e n)).1) (A.cz e) ∧
    Follows free (fun n=>(A.z n (e n)).2) (A.dz e):=
  ⟨reads cp (free.more m (fun n a=>(h.pos n _ a).1)),
    reads cp (free.more m (fun n a=>(h.pos n _ a).2)),
    reads cp (free.more m (fun n a=>(h.vel n _ a).1)),
    reads cp (free.more m (fun n a=>(h.vel n _ a).2))⟩

theorem ray (h:Clear A R J H ε) (cp:Supremum K) (m:Seen free A.t e) (i:Role):
    (A.hit i e).y=A.az e*(A.hit i e).x+A.bz e ∧
    (A.hit i e).v-A.az e*(A.hit i e).u=A.cz e*(A.hit i e).x+A.dz e:=by
  obtain ⟨x,y,u,v⟩:=h.label cp (h.visits m i)
  obtain ⟨a,b,c,d⟩:=h.edge cp m
  exact ⟨same_limit y (follows_add (a.prod x) b) ((agree_iff ..).mpr
      (free.more m (fun n l=>(h.raw n).sh _ l _ (chosen i _)))),
    same_limit (v.sub (a.prod u)) (follows_add (c.prod x) d) ((agree_iff ..).mpr
      (free.more m (fun n l=>h.rate n _ l i)))⟩

theorem ray5 (h:Clear A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>row5 0 (A.x n) (A.w n) (e n)) (A.base5 e):=by
  obtain ⟨a,b,_⟩:=h.edge cp m
  have y (i:Role):= (h.label cp (h.visits m i)).1
  exact .cons (y .C) (.cons (y .B) (.cons (y .A) (.cons a (.cons b .nil))))

theorem ray4 (h:Clear A R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>[(A.z n (e n)).1,(A.z n (e n)).2,
      (A.w n (e n)).1,(A.w n (e n)).2]) (A.base4 e):=by
  obtain ⟨a,b,c,d⟩:=h.edge cp m
  exact .cons c (.cons d (.cons a (.cons b .nil)))

end Clear
end Ridge
end
end Aperture101.Motion

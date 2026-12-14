import ApertureSubzero101
import RippleTransfer101
/- A single tolerance controls both motion defects and all seven-coordinate polynomial sublevels. -/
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
namespace Mist
theorem one_motor (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (M:Motor K):
    Fog free A.t A.pay (fun e=>Pinned M (A.hit .A e)):=by
  intro q p
  obtain ⟨N,_,δ,dp,hb⟩:=Array101.Ripple.transfer r.law r.cg r.bar r.cp R J q H ε rp jp p ep M
  obtain ⟨M',b'⟩:=tiny_after r.cp dp
  let P:=fun n i=>Box δ (A.u n i-M.X (A.x n i) (A.y n i)) ∧
    Box δ (A.v n i-M.Y (A.x n i) (A.y n i))
  refine ⟨fun n e=>P n (name .A e),free.tails ⟨N+M',?_⟩,?_⟩
  · intro n a
    have g:=hb (Nat.le_trans (show N≤n by omega) (Nat.le_of_lt (h.big n))) (h.raw n) (h.strong n)
      (h.height n) ((h.rate n).widen (Std.le_of_lt (b' n (by omega)))) (h.small n) (h.away n)
    unfold Album.pay
    rw [Nat.pow_two]
    refine Nat.le_trans (Nat.mul_le_mul_left q (star_bill (h.raw n).gr (P n))) ?_
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt g)
  intro e j a
  obtain ⟨x,y,u,v⟩:=h.label r.cp (h.visits j .A)
  have l:=follows_add ((Follows.fixed free M.i).prod x) ((Follows.fixed free M.j).prod y)
  have b:=u.sub (follows_add (follows_add (follows_add (Follows.fixed free M.p)
    ((Follows.fixed free M.a).prod x)) ((Follows.fixed free M.b).prod y)) (l.prod x))
  have c:=v.sub (follows_add (follows_add (follows_add (Follows.fixed free M.q)
    ((Follows.fixed free M.c).prod x)) ((Follows.fixed free M.d).prod y)) (l.prod y))
  let i:=atSlot .A e
  have e₁:(A.pt i).u-M.X (A.pt i).x (A.pt i).y=0:=by rw [show (A.pt i).u=M.X (A.pt i).x (A.pt i).y from a.1];grind
  have e₂:(A.pt i).v-M.Y (A.pt i).x (A.pt i).y=0:=by rw [show (A.pt i).v=M.Y (A.pt i).x (A.pt i).y from a.2];grind
  change Follows free _ ((A.pt i).u-M.X (A.pt i).x (A.pt i).y) at b
  change Follows free _ ((A.pt i).v-M.Y (A.pt i).x (A.pt i).y) at c
  rw [e₁] at b
  rw [e₂] at c
  apply free.more (free.both (b δ dp) (c δ dp))
  intro m a
  simp only [show ∀z:K,z-0=z by intros;grind] at a
  exact a

theorem untouchable (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (g:Library S):
    Fog free A.t A.pay (fun e=>∃M:Motor K,(∀x∈M.script8,S x) ∧ Pinned M (A.hit .A e)) :=
  Fog.motors g (h.one_motor r rp jp ep)

end Mist

def Robust (V:Type) (R:K) (J H D:Nat) (ε:K) (k m:Nat):Prop:=
  ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t l₁:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K},
    N≤s.length→l₁.Sublist t→s.length^2≤D*l₁.length→Raw s t X Y W R→Strong s t J→
    Height s t X Y W→Near t X U V₀ W W₀ δ→
    (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
    Distant s X Y U V₀ H ε→∀F:ChartCoef K,presented (ilist m 7) F→
    (∀e∈l₁,Box δ (script m F (tuple k X W W₀ e)))→False

structure Glaze (V K:Type) [Field K] [LE K] [LT K] (R:K) (J H D:Nat)
    (ε:K) (k m n:Nat) where
  s:List V
  t:List (Quad V)
  l:List (Quad V)
  x:V→K
  y:V→K
  u:V→K
  v:V→K
  w:Quad V→K×K
  z:Quad V→K×K
  p:ChartCoef K
  big:n<s.length
  sub:l.Sublist t
  dense:s.length^2≤D*l.length
  raw:Raw s t x y w R
  strong:Strong s t J
  height:Height s t x y w
  small:∀i∈s,Box 1 (u i) ∧ Box 1 (v i)
  rate:Near t x u v w z (tiny K n)
  pos:bounded t w R
  vel:bounded t z R
  away:Distant s x y u v H ε
  smooth:presented (ilist m 7) p
  cost:∀e∈l,Box (tiny K n) (script m p (tuple k x w z e))

theorem robust (r:Tests V K) (rp:1≤R) (jp:0<J) (dp:0<D)
    (ep:0<ε) (H k m:Nat):Robust V R J H D ε k m:=by
  apply Classical.byContradiction
  intro no
  have build (n:Nat):Nonempty (Glaze V K R J H D ε k m n):=by
    apply Classical.byContradiction
    intro p
    apply no
    refine ⟨n+1,Nat.succ_pos _,_,tiny_pos K n,?_⟩
    intro s t L₀ x y u v w z b sub d j a h c l q g e f i eq
    exact p ⟨⟨s,t,L₀,x,y,u,v,w,z,f,b,sub,d,j,a,h,l,c,q,g,e,i,eq⟩⟩
  let L:=fun n=>choice (build n)
  let A:Album V K:=⟨fun n=>(L n).s,fun n=>(L n).t,fun n=>(L n).x,fun n=>(L n).y,
    fun n=>(L n).u,fun n=>(L n).v,fun n=>(L n).w,fun n=>(L n).z⟩
  have u:Mist A R J H ε:=⟨fun n=>(L n).big,fun n=>(L n).raw,fun n=>(L n).strong,
    fun n=>(L n).height,fun n=>(L n).small,fun n=>(L n).rate,fun n=>(L n).pos,
    fun n=>(L n).vel,fun n=>(L n).away⟩
  have g:Thick A (fun n=>(L n).l):=⟨fun n=>(L n).sub,D,dp,free.all (fun n=>(L n).dense)⟩
  exact u.operate r rp jp (fun g=>u.untouchable r rp jp ep g) g (k:=k) (m:=m) (P:=fun n=>(L n).p)
    (fun n=>⟨(L n).smooth,(L n).cost⟩)

theorem sleet (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (H k m:Nat):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→Near t X U V₀ W W₀ δ→
      (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
      Distant s X Y U V₀ H ε→∀F:ChartCoef K,presented (ilist m 7) F→
      D*count t (fun e=>Box δ (script m F (tuple k X W W₀ e)))<s.length^2:=by
  obtain ⟨N,np,δ,p,h⟩:=robust (V:=V) ⟨law,cg,bar,cp⟩ rp jp dp ep H k m
  refine ⟨N,np,δ,p,?_⟩
  intro s t X Y U V₀ W W₀ n r st b g u i v q F f
  apply Nat.lt_of_not_ge
  intro j
  let l:=select t (fun e=>Box δ (script m F (tuple k X W W₀ e)))
  exact h n (show l.Sublist t from List.filter_sublist) j r st b g u i v q F f
    (fun _ a=>(select_in a).2)

end Ridge
end
end Aperture101.Motion

import ApertureSurf101
import ReedFinish101
/- An exact relation on the seven-element array would survive as a nonzero relation on the four real center axes. -/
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

open Array101.Reed (tuple above bounded)
variable {P:Nat→ChartCoef K}

theorem dim_cut {i:ExpKey} (h:i∈ilist m 7):
    ∃a∈ilist m 3,∃b∈ilist m 4,i=a++b:=by
  obtain ⟨p,f,x,g,rfl⟩:=in_ilist.mp h
  obtain ⟨q,u,y,v,rfl⟩:=in_ilist.mp g
  obtain ⟨r,b,z,c,rfl⟩:=in_ilist.mp v
  exact ⟨[p,q,r],i_cons f (i_cons u (i_cons b (by simp [ilist]))),z,c,rfl⟩

theorem dim_join {i j:ExpKey} (h:i∈ilist m 3) (k:j∈ilist m 4):i++j∈ilist m 7:=by
  obtain ⟨p,f,x,g,rfl⟩:=in_ilist.mp h
  obtain ⟨q,u,y,v,rfl⟩:=in_ilist.mp g
  obtain ⟨r,b,z,c,rfl⟩:=in_ilist.mp v
  rw [List.mem_singleton.mp c]
  exact i_cons f (i_cons u (i_cons b k))

def Full (A:Album V K) (k m:Nat) (P:Nat→ChartCoef K):Prop:=
  ∀n,presented (ilist m 7) (P n) ∧ ∀e∈A.t n,script m (P n) (tuple k (A.x n) (A.w n) (A.z n) e)=0

theorem not_tiny (cp:Supremum K) (a:K) (ne:a≠0):∃j:Nat,¬Box (tiny K j+tiny K j) a:=by
  have p:0<rad a:=by
    have n:¬rad a≤0:=by rw [rad_box];unfold Box;grind
    grind
  have e:=Field.mul_inv_cancel (by grind : (2:K)≠0)
  have c:0<(2:K)⁻¹*rad a:=by grind
  obtain ⟨j,u⟩:=tiny_after cp c
  have f:=u j (Nat.le_refl _)
  refine ⟨j,?_⟩
  rw [←rad_box]
  grind

theorem Clear.eliminate (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R)
    (b:Full A k m P) {a:ExpKey} (p:a∈ilist m 3)
    (f:∀i∈ilist m 4,Follows free (fun n=>P n (a++i)) (F i)):
    Fog free A.t A.pay (fun e=>script m F (A.base4 e)≠0):=by
  have w (j:Nat):Fog free A.t A.pay
      (fun e=>¬Box (tiny K j+tiny K j) (script m F (A.base4 e))):=by
    intro q _
    obtain ⟨N,_,hb⟩:=Array101.Reed.finish r.law r.cg r.bar r.cp R q k m rp _ (tiny_pos K j)
    refine ⟨fun n=>above m (tiny K j) (P n) (A.w n) (A.z n),free.tails ⟨N,?_⟩,?_⟩
    · intro n d
      have u:∀x∈A.s n,Box R (A.u n x):=by
        intro x e
        have a:=(h.small n x e).1
        unfold Box at *;grind
      exact Nat.le_of_lt (hb (h.raw n) (Nat.le_trans d (Nat.le_of_lt (h.big n)))
        (h.pos n) (h.vel n) u (h.rate n) (P n) (b n).1.1 (b n).2)
    intro e t d
    have y:=(h.ray4 r.cp t).scripted (n:=m) (G:=fun n i=>P n (a++i)) (F:=F) f
    apply free.more (y _ (tiny_pos K j))
    intro n v
    refine ⟨a,p,?_⟩
    have k:=rad_box (script m (fun i=>P n (a++i))
      [(A.z n (e n)).1,(A.z n (e n)).2,(A.w n (e n)).1,(A.w n (e n)).2]) (tiny K j)
    unfold Box at d v k
    grind only
  exact (Fog.sequence w).mono (fun _ _ v=>not_tiny r.cp _ v)

theorem Clear.reject (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R)
    (jp:0<J) (ep:0<ε) (g:Thick A A.t) (b:Full A k m P):False:=by
  obtain ⟨f,⟨i,t,ne⟩,u⟩:=polish_limit (A:=free) (F:=P) (o:=ilist m 7) r.cp
    (free.all (fun n=>(b n).1))
  obtain ⟨a,p,c,v,rfl⟩:=dim_cut t
  have d:=h.eliminate r rp b (F:=fun j=>f (a++j)) p (fun j q=>u _ (dim_join p q))
  obtain ⟨E,_,y,h₀⟩:=g.cut d
  exact h.escape r rp jp ep y (n:=m) (F:=fun j=>f (a++j)) ⟨c,v,ne⟩
    (fun e m=>Classical.byContradiction (h₀ e m))

def Safe (V:Type) (R:K) (J H D:Nat) (ε:K) (k m:Nat):Prop:=
  ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K},
    N≤s.length→s.length^2≤D*t.length→Raw s t X Y W R→Strong s t J→
    Height s t X Y W→compatible t X U V₀ W W₀→
    (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
    Distant s X Y U V₀ H ε→∀F:ChartCoef K,(∃i∈ilist m 7,F i≠0)→
    (∀e∈t,script m F (tuple k X W W₀ e)=0)→False

structure Failure (V K:Type) [Field K] [LE K] [LT K] (R:K) (J H D:Nat)
    (ε:K) (k m n:Nat) where
  s:List V
  t:List (Quad V)
  x:V→K
  y:V→K
  u:V→K
  v:V→K
  w:Quad V→K×K
  z:Quad V→K×K
  p:ChartCoef K
  big:n<s.length
  dense:s.length^2≤D*t.length
  raw:Raw s t x y w R
  strong:Strong s t J
  height:Height s t x y w
  small:∀i∈s,Box 1 (u i) ∧ Box 1 (v i)
  rate:compatible t x u v w z
  pos:bounded t w R
  vel:bounded t z R
  away:Distant s x y u v H ε
  smooth:presented (ilist m 7) p
  cost:∀e∈t,script m p (tuple k x w z e)=0

theorem safe (r:Tests V K) (rp:1≤R) (jp:0<J) (dp:0<D)
    (ep:0<ε) (H k m:Nat):Safe V R J H D ε k m:=by
  apply Classical.byContradiction
  intro no
  have build (n:Nat):Nonempty (Failure V K R J H D ε k m n):=by
    apply Classical.byContradiction
    intro p
    apply no
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    intro s t x y u v w z b d j a h c l q g e f i eq
    obtain ⟨α,ok⟩:=polish i
    apply p
    refine ⟨⟨s,t,x,y,u,v,w,z,_,b,d,j,a,h,l,c,q,g,e,ok,?_⟩⟩
    intro e a
    rw [script_scale,eq e a]
    grind
  let L:=fun n=>choice (build n)
  let A:Album V K:=⟨fun n=>(L n).s,fun n=>(L n).t,fun n=>(L n).x,fun n=>(L n).y,
    fun n=>(L n).u,fun n=>(L n).v,fun n=>(L n).w,fun n=>(L n).z⟩
  have u:Clear A R J H ε:=⟨fun n=>(L n).big,fun n=>(L n).raw,fun n=>(L n).strong,
    fun n=>(L n).height,fun n=>(L n).small,fun n=>(L n).rate,fun n=>(L n).pos,
    fun n=>(L n).vel,fun n=>(L n).away⟩
  have g:Thick A A.t:=⟨fun _=>List.Sublist.refl _,D,dp,free.all (fun n=>(L n).dense)⟩
  exact u.reject r rp jp ep g (k:=k) (m:=m) (P:=fun n=>(L n).p)
    (fun n=>⟨(L n).smooth,(L n).cost⟩)

end Ridge
end
end Aperture101.Motion

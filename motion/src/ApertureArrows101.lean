import ApertureBows101
/- Restricted-table normalization is retained while the actual relation can be confined to an arbitrary dense subtable. -/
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
def Restricted (A:Album V K) (E:Nat→List (Quad V)) (k m:Nat) (P:Nat→ChartCoef K):Prop:=
  ∀n,presented (ilist m 7) (P n) ∧ ∀e∈E n,script m (P n) (tuple k (A.x n) (A.w n) (A.z n) e)=0

theorem Clear.extract_core (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R)
    (sub:∀n,(E n).Sublist (A.t n)) (b:Restricted A E k m P) {a:ExpKey} (p:a∈ilist m 3)
    (f:∀i∈ilist m 4,Follows free (fun n=>P n (a++i)) (F i)):
    Fog free E A.pay (fun e=>script m F (A.base4 e)≠0):=by
  have w (j:Nat):Fog free E A.pay
      (fun e=>¬Box (tiny K j+tiny K j) (script m F (A.base4 e))):=by
    intro q _
    obtain ⟨N,_,hb⟩:=Array101.Reed.finish r.law r.cg r.bar r.cp R q k m rp _ (tiny_pos K j)
    refine ⟨fun n=>above m (tiny K j) (P n) (A.w n) (A.z n),free.tails ⟨N,?_⟩,?_⟩
    · intro n d
      have u:∀x∈A.s n,Box R (A.u n x):=by
        intro x e
        have a:=(h.small n x e).1
        unfold Box at *;grind
      exact Nat.le_of_lt (hb ((h.raw n).restrict (sub n)) (Nat.le_trans d (Nat.le_of_lt (h.big n)))
        (fun e m=>h.pos n e ((sub n).subset m)) (fun e m=>h.vel n e ((sub n).subset m)) u
        (fun e m=>h.rate n e ((sub n).subset m)) (P n) (b n).1.1 (b n).2)
    intro e t d
    have y:=(h.ray4 r.cp (Seen.down sub t)).scripted (n:=m) (G:=fun n i=>P n (a++i)) (F:=F) f
    apply free.more (y _ (tiny_pos K j))
    intro n v
    refine ⟨a,p,?_⟩
    have k:=rad_box (script m (fun i=>P n (a++i))
      [(A.z n (e n)).1,(A.z n (e n)).2,(A.w n (e n)).1,(A.w n (e n)).2]) (tiny K j)
    unfold Box at d v k
    grind only
  exact (Fog.sequence w).mono (fun _ _ v=>not_tiny r.cp _ v)

theorem Clear.operate (h:Clear A R J H ε) (r:Tests V K) (rp:1≤R)
    (jp:0<J) (ep:0<ε) (g:Thick A E) (b:Restricted A E k m P):False:=by
  obtain ⟨f,⟨i,t,ne⟩,u⟩:=polish_limit (A:=free) (F:=P) (o:=ilist m 7) r.cp
    (free.all (fun n=>(b n).1))
  obtain ⟨a,p,c,v,rfl⟩:=dim_cut t
  have d:=h.extract_core r rp g.1 b (F:=fun j=>f (a++j)) p (fun j q=>u _ (dim_join p q))
  obtain ⟨D,p,za⟩:=g.2
  obtain ⟨e,b,u,h₀⟩:=d.crop p (fun _=>List.Sublist.refl _) za
  have y:Thick A e:=⟨fun n=>(b n).trans (g.1 n),2*D,by omega,u⟩
  exact h.escape r rp jp ep y (n:=m) (F:=fun j=>f (a++j)) ⟨c,v,ne⟩
    (fun e m=>Classical.byContradiction (h₀ e m))

def OpenPlot (V:Type) (R:K) (J H D:Nat) (ε:K) (k m:Nat):Prop:=
  ∃N:Nat,0<N ∧ ∀{s:List V} {t l₁:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K},
    N≤s.length→l₁.Sublist t→s.length^2≤D*l₁.length→Raw s t X Y W R→Strong s t J→
    Height s t X Y W→compatible t X U V₀ W W₀→
    (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
    Distant s X Y U V₀ H ε→∀F:ChartCoef K,(∃i∈ilist m 7,F i≠0)→
    (∀e∈l₁,script m F (tuple k X W W₀ e)=0)→False

structure Scar (V K:Type) [Field K] [LE K] [LT K] (R:K) (J H D:Nat)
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
  rate:compatible t x u v w z
  pos:bounded t w R
  vel:bounded t z R
  away:Distant s x y u v H ε
  smooth:presented (ilist m 7) p
  cost:∀e∈l,script m p (tuple k x w z e)=0

theorem high_cut (r:Tests V K) (rp:1≤R) (jp:0<J) (dp:0<D)
    (ep:0<ε) (H k m:Nat):OpenPlot V R J H D ε k m:=by
  apply Classical.byContradiction
  intro no
  have build (n:Nat):Nonempty (Scar V K R J H D ε k m n):=by
    apply Classical.byContradiction
    intro p
    apply no
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    intro s t L₀ x y u v w z b sub d j a h c l q g e f i eq
    obtain ⟨α,ok⟩:=polish i
    apply p
    refine ⟨⟨s,t,L₀,x,y,u,v,w,z,_,b,sub,d,j,a,h,l,c,q,g,e,ok,?_⟩⟩
    intro e a
    rw [script_scale,eq e a]
    grind
  let L:=fun n=>choice (build n)
  let A:Album V K:=⟨fun n=>(L n).s,fun n=>(L n).t,fun n=>(L n).x,fun n=>(L n).y,
    fun n=>(L n).u,fun n=>(L n).v,fun n=>(L n).w,fun n=>(L n).z⟩
  have u:Clear A R J H ε:=⟨fun n=>(L n).big,fun n=>(L n).raw,fun n=>(L n).strong,
    fun n=>(L n).height,fun n=>(L n).small,fun n=>(L n).rate,fun n=>(L n).pos,
    fun n=>(L n).vel,fun n=>(L n).away⟩
  have g:Thick A (fun n=>(L n).l):=⟨fun n=>(L n).sub,D,dp,free.all (fun n=>(L n).dense)⟩
  exact u.operate r rp jp ep g (k:=k) (m:=m) (P:=fun n=>(L n).p)
    (fun n=>⟨(L n).smooth,(L n).cost⟩)

end Ridge
end
end Aperture101.Motion

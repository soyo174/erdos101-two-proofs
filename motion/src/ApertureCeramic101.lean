import ApertureVeiling101
/- Soft-frame amplification: a sparse five-variable base implies sparse seven-variable motion responses. -/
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

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

def Steady (V:Type) (R:K) (J H D:Nat) (ε:K) (k m q:Nat):Prop:=
  ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t l₁:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
    N≤s.length→l₁.Sublist t→s.length^2≤D*l₁.length→Raw s t X Y W R→Strong s t J→
    Height s t X Y W→Near t X U V₀ W W₀ δ→
    (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
    Framelet s t X Y Z σ τ H R ε δ→
      Remote s X Y U V₀ (fun p=>tones (Z p)) H ε→∀F:ChartCoef K,presented (ilist m (7+2*q)) F→
    (∀e∈l₁,Box δ (script m F (long7 k X W W₀ σ τ e)))→False

structure Shield (V K:Type) [Field K] [LE K] [LT K] (R:K) (J H D:Nat)
    (ε:K) (k m q n:Nat) where
  s:List V
  t:List (Quad V)
  l:List (Quad V)
  x:V→K
  y:V→K
  u:V→K
  v:V→K
  w:Quad V→K×K
  z:Quad V→K×K
  frame:V→Fin (q+1+1)→K
  σ:Quad V→Fin (q+1+1)→K
  τ:Quad V→Fin (q+1+1)→K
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
  ready:Framelet s t x y frame σ τ H R ε (tiny K n)
  away:Remote s x y u v (fun p=>tones (frame p)) H ε
  smooth:presented (ilist m (7+2*q)) p
  cost:∀e∈l,Box (tiny K n) (script m p (long7 k x w z σ τ e))

theorem steady (r:Tests V K) (rp:1≤R) (jp:0<J) (dp:0<D)
    (ep:0<ε) (k m q:Nat) (prev:Preview V R J H ε q):Steady V R J H D ε k m q:=by
  apply Classical.byContradiction
  intro no
  have build (n:Nat):Nonempty (Shield V K R J H D ε k m q n):=by
    apply Classical.byContradiction
    intro p
    apply no
    refine ⟨n+1,Nat.succ_pos _,_,tiny_pos K n,?_⟩
    intro s t L₀ x y u v w z Z c₁ d₁ b sub d j a h c l q g u₁ e f i eq
    exact p ⟨⟨s,t,L₀,x,y,u,v,w,z,Z,c₁,d₁,f,b,sub,d,j,a,h,l,c,q,g,u₁,e,i,eq⟩⟩
  let L:=fun n=>choice (build n)
  let A:Album V K:=⟨fun n=>(L n).s,fun n=>(L n).t,fun n=>(L n).x,fun n=>(L n).y,
    fun n=>(L n).u,fun n=>(L n).v,fun n=>(L n).w,fun n=>(L n).z⟩
  have u:Mist A R J H ε:=⟨fun n=>(L n).big,fun n=>(L n).raw,fun n=>(L n).strong,
    fun n=>(L n).height,fun n=>(L n).small,fun n=>(L n).rate,fun n=>(L n).pos,
    fun n=>(L n).vel,fun n=>(L n).away.plain⟩
  let P:Prism V K q:=⟨fun n=>(L n).frame,fun n=>(L n).σ,fun n=>(L n).τ⟩
  have p:Batch A P R J H ε:=⟨u,fun n=>(L n).ready,(fun n=>(L n).away),prev⟩
  have g:Thick A (fun n=>(L n).l):=⟨fun n=>(L n).sub,D,dp,free.all (fun n=>(L n).dense)⟩
  exact p.operate r rp jp ep g (k:=k) (m:=m) (G₀:=fun n=>(L n).p)
    (fun n=>⟨(L n).smooth,(L n).cost⟩)

theorem advance (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (k m q:Nat) (prev:Preview V R J H ε q):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→Near t X U V₀ W W₀ δ→
      (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
      Framelet s t X Y Z σ τ H R ε δ→
      Remote s X Y U V₀ (fun p=>tones (Z p)) H ε→∀F:ChartCoef K,presented (ilist m (7+2*q)) F→
      D*count t (fun e=>Box δ (script m F (long7 k X W W₀ σ τ e)))<s.length^2:=by
  obtain ⟨N,np,δ,p,h⟩:=steady (V:=V) ⟨law,cg,bar,cp⟩ rp jp dp ep k m q prev
  refine ⟨N,np,δ,p,?_⟩
  intro s t X Y U V₀ W W₀ Z σ τ n r st b g u i v l₀ q F f
  apply Nat.lt_of_not_ge
  intro j
  let l:=select t (fun e=>Box δ (script m F (long7 k X W W₀ σ τ e)))
  exact h n (show l.Sublist t from List.filter_sublist) j r st b g u i v l₀ q F f
    (fun _ a=>(select_in a).2)


theorem advance_exact (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (k m q:Nat) (prev:Preview V R J H ε q) (v:∃i∈ilist m (7+2*q),F i≠0):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→Near t X U V₀ W W₀ δ→
      (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
      Framelet s t X Y Z σ τ H R ε δ→
      Remote s X Y U V₀ (fun p=>tones (Z p)) H ε→
      D*count t (fun e=>Box δ (script m F (long7 k X W W₀ σ τ e)))<s.length^2:=by
  obtain ⟨N,np,δ,p,h⟩:=advance law cg bar cp rp jp dp ep k m q prev
  obtain ⟨a,b⟩:=polish v
  have u:=mag_nonneg a
  obtain ⟨θ,j,z⟩:=scale_down (show 0<1+rad a by grind) p
  have g:=OrderedRing.mul_nonneg (Std.le_of_lt j) u
  have f:θ≤δ:=by grind
  refine ⟨N,np,θ,j,?_⟩
  intro s t X Y U V₀ W W₀ Z σ τ n r st d c m₀ l₁ l₂ d₁ q
  have t₁:=h n r st d (c.widen f) m₀ l₁ l₂ (d₁.widen f) q _ b
  apply Nat.lt_of_le_of_lt _ t₁
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e _ t
  rw [script_scale,←rad_box]
  exact Std.le_trans (product (Std.le_refl (rad a)) ((rad_box _ _).mpr t)) (by grind)

end Slurry
end Ridge
end
end Aperture101.Motion

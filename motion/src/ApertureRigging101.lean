import ApertureWinch101
/- Compatible velocity projection on Strong height-normalized charts, charged only off the genuine vertical kernel. -/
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

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}

def Fits (t:List (Quad V)) (X:V→K) (W:Quad V→K×K) (r:Mode V K):=
  ∃S:Quad V→K×K,compatible t X r.u r.v W S

def Controls (s:List V) (t:List (Quad V)) (X:V→K) (G:List V):=
  ∀(z:V→K)(a b:Quad V→K),Lift t X z a b→(∀i∈G,z i=0)→∀i∈s,z i=0

def Detects (s:List V) (t:List (Quad V)) (X:V→K) (F:List V) (C:K):Prop:=
  ∀{z:V→K}{S:Quad V→K×K}{η:K},Soft t X z S η→0≤η→
    (∀i∈F,Box η (z i))→∀j∈s,Box (C*η) (z j)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem fits_linear (t:List (Quad V)) (X:V→K) (W:Quad V→K×K):
    LinearFamily (Fits t X W):=by
  constructor
  · rintro r h ⟨A,ha⟩ ⟨B,hb⟩ c
    refine ⟨fun e=>((A e).1-c*(B e).1,(A e).2-c*(B e).2),?_⟩
    intro e m j
    have:=ha e m j
    have:=hb e m j
    simp only [reset]
    grind only
  · rintro r ⟨A,ha⟩ c
    refine ⟨fun e=>(c*(A e).1,c*(A e).2),?_⟩
    intro e m j
    have:=ha e m j
    simp only [scale]
    grind only

theorem Detects.clean (d:Detects s t X F₀ L):Controls s t X F₀:=by
  intro z a b h u i m
  have q:Soft t X z (fun e=>(a e,b e)) 0:=by
    intro e f j
    rw [h e f j]
    unfold Box
    grind
  have v:=d q (Std.le_refl _) (by intro k g;rw [u k g];unfold Box;grind) i m
  unfold Box at v
  grind

variable {l₀:Sheet V K}

theorem Register.controls (q:Register s F₀ (Fits t X W) l₀) (d:Detects s t X F₀ L):
    Controls s t X (good s l₀):=by
  intro z a b h u
  let r:Mode V K:=⟨fun _=>0,z⟩
  have k:Fits t X W r:=by
    refine ⟨fun e=>(a e,b e),?_⟩
    intro e m j
    change z (name j e)-(W e).1*0=_
    rw [h e m j]
    grind
  exact d.clean z a b h (q.unique r k (fun _ _=>rfl) u)

theorem scale_pos (i:Nat):0<(3:K)^i:=by
  induction i with
  | zero=>rw [Semiring.pow_zero];grind
  | succ i ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_pos ih (by grind)

theorem scale_inc {n m:Nat} (h:n≤m):(3:K)^n≤3^m:=by
  induction h with
  | refl=>exact Std.le_refl _
  | step h ih=>rw [Semiring.pow_succ];have:=scale_pos (K:=K) n;grind

theorem Register.control (q:Register s F₀ (Fits t X W) l₀) (d:Detects s t X F₀ L)
    (g:Raw s t X Y W R) (h:Height s t X Y W) (u:F₀.length≤m)
    (a:Fits t X W r) (b:Small s r 1):
    Fits t X W (play l₀ r) ∧ Small s (play l₀ r) (3^m) ∧
    ∀i∈s,Box (L*(2*3^m)) ((play l₀ r).v i):=by
  obtain ⟨k,y,w⟩:=q.paid r a 1 (by grind) b
  rw [Semiring.mul_one] at w
  have v:Small s (play l₀ r) (3^m):=fun i x=>Std.le_trans (w i x)
    (scale_inc (by have:=q.count;omega))
  refine ⟨k,v,?_⟩
  obtain ⟨S,l⟩:=k
  have p:Soft t X (play l₀ r).v S (2*3^m):=by
    intro e z j
    have h₁:=l e z j
    have h₂:=product (Array101.Reed.slope g h z) (v _ (Array101.Meadow.seen g z j))
    rw [←rad_box,←h₁]
    rw [show (play l₀ r).v (name j e)-((play l₀ r).v (name j e)-
      (W e).1*(play l₀ r).u (name j e))=(W e).1*(play l₀ r).u (name j e) by grind]
    exact h₂
  have z:=scale_pos (K:=K) m
  exact d p (by grind) (fun i x=>by rw [y i x];unfold Box;grind)


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem same_angle (e:spent s l₀=0) (r:Mode V K):
    ∀i∈s,(play l₀ r).u i=r.u i:=by
  induction l₀ generalizing r with
  | nil=>exact fun _ _=>rfl
  | cons a l ih=>
    obtain ⟨p,h⟩:=a
    rw [spent] at e
    split at e
    · rename_i q
      intro i v
      rw [play,ih e _ i v,reset_quiet q _ _ i v]
    · omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem untouched (s:List V) (u:stopped s r) (a:∀e∈l₀,e.1∈s):play l₀ r=r:=by
  induction l₀ with
  | nil=>rfl
  | cons a₀ l ih=>
    obtain ⟨p,h⟩:=a₀
    have z:=u p (a (p,h) (by simp))
    have e:reset r h (r.v p)=r:=by
      rw [z]
      unfold reset
      simp only [Semiring.zero_mul]
      congr <;> funext i <;> grind
    rw [play,e]
    exact ih (fun i v=>a i (List.mem_cons_of_mem _ v))

theorem compress (cp:Supremum K) (R:K) (J:Nat) (rp:1≤R):
    ∃m:Nat,∃L:K,0<L ∧
    ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
      2≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→
      ∃F:List V,F⊆s ∧ F.length<m ∧ ∃l:Sheet V K,
        Register s F (Fits t X W) l ∧ Controls s t X (good s l) ∧
        ∀r:Mode V K,Fits t X W r→Small s r 1→
         Fits t X W (play l r) ∧ Small s (play l r) (3^m) ∧
         ∀i∈s,Box L ((play l r).v i):=by
  obtain ⟨m,C,p,f⟩:=Array101.Ripple.anchors (V:=V) cp R J rp
  refine ⟨m,C*(2*3^m),OrderedRing.mul_pos p (OrderedRing.mul_pos (by grind) (scale_pos m)),?_⟩
  intro s t X Y W u g j h
  obtain ⟨F,v,z,d⟩:=f u g j
  obtain ⟨l,r⟩:=register cp (fits_linear t X W) s F
  exact ⟨F,v,z,l,r,r.controls d,fun _ a b=>r.control d g h (by omega) a b⟩

end Compression
end Ridge
end
end Aperture101.Motion

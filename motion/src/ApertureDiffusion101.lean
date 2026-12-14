import ApertureTempera101
/- A finite error budget for removing arbitrary augmented fields with only soft scalar incidence. -/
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

theorem draw_close {f g:ι→K} (h:0≤R) (p:Box R x) (d:0≤δ)
    (u:∀i∈ℓ,Box δ (f i-g i)) (A:List (Rail K)) (o:Bool):
    rad (Atrium.draw A (ℓ.map f) o x-Atrium.draw A (ℓ.map g) o x)≤price R A*δ:=by
  induction A generalizing ℓ with
  | nil=>simp only [Atrium.draw,price,rad_box,Box];grind
  | cons i A ih=>
    cases ℓ with
    | nil=>
      have:=OrderedRing.mul_nonneg (price_le h (i::A)) d
      simp only [List.map_nil,Atrium.draw,rad_box,Box]
      grind
    | cons z l=>
      have a:=ih (ℓ:=l) (fun _ k=>u _ (List.mem_cons.mpr (.inr k)))
      have b:rad (plumb i o x)≤rad i.1+rad i.2.1+rad i.2.2*R:=by
        have c:=rad_add (rail i o) (i.2.2*x)
        have w:=product (Std.le_refl (rad i.2.2)) ((rad_box _ _).mpr p)
        have:=mag_nonneg i.1;have:=mag_nonneg i.2.1
        unfold plumb;unfold rail at *
        split at * <;> grind
      have w:=product b ((rad_box _ _).mpr (u z (by simp)))
      simp only [List.map_cons,Atrium.draw,price]
      have d₁:=rad_add (plumb i o x*(f z-g z)) (Atrium.draw A (l.map f) o x-Atrium.draw A (l.map g) o x)
      rw [show plumb i o x*f z+Atrium.draw A (l.map f) o x-
        (plumb i o x*g z+Atrium.draw A (l.map g) o x)=plumb i o x*(f z-g z)+
        (Atrium.draw A (l.map f) o x-Atrium.draw A (l.map g) o x) by grind,
        Semiring.right_distrib]
      grind only

def Blurred (t:List (Quad V)) (X:V→K) (Z:V→List K) (B:Quad V→List (K×K)) (R δ:K):Prop:=
  ∀e∈t,∀i:Role,∀A:List (Rail K),∀o:Bool,∀x:K,Box R x→
    let p:=name i e
    rad (Atrium.draw A (Z p) o x-Atrium.draw A (aug (B e) (X p)) o x)≤price R A*δ

theorem Family.blurred
    (f:Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ L δ) (h:0≤R) (d:0≤δ):
    Blurred t X (fun i=>tones (Y₁ i)) (fun e=>outlines (σ₁ e) (τ₁ e)) R δ:=by
  intro e v i A o x u
  simp only [tones,outlines,aug,List.map_map]
  apply draw_close h u d
  intro a _
  exact f.lines a.succ (List.mem_finRange _) e v i

theorem cut_near (r:Raw s t X Y W R) (rp:1≤R) (v:Height s t X Y W)
    (h:Blurred t X Z₀ C₀ R δ) (c:Near t X U₀ V₀ W W₀ δ) (M:Motor K) (A:List (Rail K)):
    Near t X (trimX X Y U₀ Z₀ M A) (trimY X Y V₀ Z₀ M A) W
      (fun e=>cache M A (W e) (C₀ e) (W₀ e)) (δ*(1+3*price R A)):=by
  intro e m i
  let p:=name i e
  have y:=r.sh _ m _ (chosen i e)
  have f:=M.first y
  have z:=draw_identity A (C₀ e) y
  have a:p∈s:=Array101.Meadow.seen r m i
  have j:=product (Array101.Reed.slope r v m) (h e m i A false _ (r.bx p a))
  have k:=h e m i A true _ ((v.small p a).widen rp)
  have l:=c e m i
  dsimp only [trimX,trimY,cache]
  rw [rad_box] at j k
  unfold Box at j k l ⊢
  unfold p at j k
  grind only

theorem gauged (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B H:Nat) (ε:K)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε) (M:Motor K) (A:List (Rail K)):
    ∃N:Nat,0<N ∧ ∃η:K,0<η ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K}
        {Z:V→List K} {C:Quad V→List (K×K)},
      N≤s.length→Raw s T x y w R→Strong s T d→Height s T x y w→
      Blurred T x Z C R η→(∀p∈s,∀z∈Z p,rad z≤1)→
      Near T x U V₀ w S η→(∀i∈s,Box 1 (U i)∧Box 1 (V₀ i))→
      Remote s x y U V₀ Z H ε→
        B*count s (low (trimX x y U Z M A) (trimY x y V₀ Z M A) η)<s.length:=by
  let H₀:=brim M R+price R A
  have pos:0≤R:=by grind
  have ap:1≤H₀:=by have:=brim_pos M rp;have:=price_le pos A;unfold H₀;grind
  have lp:1≤Array101.Reed.room R (H₀+1):=by
    have:=OrderedRing.mul_nonneg (show 0≤H₀ by grind) pos
    unfold Array101.Reed.room;grind
  obtain ⟨N,np,η,p,r⟩:=surge law cg bar cp _ d B H lp dp bp ep
  let ξ₀:=if η≤1 then η else 1
  have ξ₁:0<ξ₀:=by unfold ξ₀;split <;> grind
  have ξ₂:ξ₀≤1 ∧ ξ₀≤η:=by unfold ξ₀;split <;> grind
  have cc:=price_le pos A
  obtain ⟨θ,θp,θz⟩:=scale_down (show 0<1+3*price R A by grind) ξ₁
  have θl:θ≤η:=by have:=OrderedRing.mul_nonneg (Std.le_of_lt θp) cc;grind
  refine ⟨N,np,θ,θp,?_⟩
  intro s T x y U V₀ w S Z C n q z h j a c b g
  have t (i:V) (m:i∈s):low (trimX x y U Z M A) (trimY x y V₀ Z M A) H₀ i:=by
    obtain ⟨k,l⟩:=motorBound M rp (q.bx _ m) (h.small _ m)
    obtain ⟨f,d⟩:=b _ m
    have ξ:=draw_bound pos (q.bx _ m) (a _ m) A false
    have ζ:=draw_bound pos ((h.small _ m).widen rp) (a _ m) A true
    have b₁:=rad_add (M.X (x i) (y i)) (Atrium.draw A (Z i) false (x i))
    have b₂:=rad_add (M.Y (x i) (y i)) (Atrium.draw A (Z i) true (y i))
    dsimp only [low,trimX,trimY,H₀,brim]
    rw [Semiring.add_assoc,←rad_box,←rad_box]
    exact ⟨Array101.Reed.diff ((rad_box _ _).mpr f) (by grind),
      Array101.Reed.diff ((rad_box _ _).mpr d) (by grind)⟩
  have c₀:=cut_near q rp h j c M A
  rw [θz] at c₀
  have y₀:=raised q h c₀ ξ₂.1 rp ap t
  have r₀:=r n (y₀.widen ξ₂.2) z (g M A)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B
    (count_mono _ (fun i _=>low_widen θl i))) r₀

end Slurry
end Ridge
end
end Aperture101.Motion

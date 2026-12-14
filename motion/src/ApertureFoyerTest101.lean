import ApertureFoyerFamily101
/- The inverse inequality is needed only at each fixed tolerance on an ultrafilter-large set. Supports, labels, scales and mother columns may move. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}

open Beacon (rename renamed)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Z₁:I→K} {W₁:Quad I→K×K} {u₀:I}
open Aperture101.Burst.Meter (Gauge)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {P:(V→K)→Prop} {G:List V} {f g:V→K}
variable {A:Ultra} {ss:Nat→List I} {tt:Nat→List (Quad I)} {ρρ:Nat→V→I}
  {XX YY YY₀:Nat→I→K} {WW WW₀:Nat→Quad I→K×K} {rR dd:Nat→K}

open Array101.Harp (Linear dot dot_linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ZZ:Nat→I→Fin m→K} {C:K}

def Robust (s:List V) (ρ:V→I) (T:List (Quad I)) (X:I→K) (Z:I→Fin m→K)
    (R C ε:K):Prop:=
  (∀j,Scalar T X (fun i=>Z i j)) ∧ (∀i∈s,∀j,Box R (Z (ρ i) j)) ∧
  ∀a:Fin m→K,(∀i∈s,Box ε (dot (Z (ρ i)) a))→∀j,Box (C*ε) (a j)

theorem vanish (cp:Supremum K) (u:∀ε:K,0<ε→Box (C*ε) x):x=0:=by
  have h:=Meridian.compare_limit (Follows.fixed free (rad x))
    ((Follows.fixed free C).prod (Meridian.tiny_follows cp))
    (free.all (fun n=> (Net.rad_box _ _).mpr (u _ (Meridian.tiny_pos K n))))
  simp only [Semiring.mul_zero] at h
  rw [Net.rad_box] at h
  unfold Box at h
  grind

theorem Proto.family (e:∀j,Proto A s ρρ tt XX (fun i=>M i j))
    (r:∀a,(∀i∈s,dot (M i) a=0)→∀i,a i=0):
    Enough s (Proto A s ρρ tt XX) m:=
  Enough.family (space _ _ _ _ _) (zero _ _ _ _ _) e r

theorem Proto.test (cp:Supremum K)
    (b:∀ε:K,0<ε→A.p (fun n=>Robust s (ρρ n) (tt n) (XX n) (ZZ n) R C ε)):
    Enough s (Proto A s ρρ tt XX) m:=by
  have g:=b 1 (by grind)
  have get (i:V) (j:Fin m):∃z:K,i∈s→Follows A (fun n=>ZZ n (ρρ n i) j) z:=by
    by_cases p:i∈s
    · obtain ⟨z,h⟩:=Germ.bounded (x:=fun n=>ZZ n (ρρ n i) j) (t:=R) cp
        (A.more g (fun _ l=>l.2.1 _ p j))
      exact ⟨_,fun _=>h⟩
    exact ⟨0,fun k=>(p k).elim⟩
  let M:=fun i j=>Classical.choose (get i j)
  have l (i:V) (u:i∈s) (j:Fin m):Follows A (fun n=>ZZ n (ρρ n i) j) (M i j):=
    Classical.choose_spec (get i j) u
  apply family (M:=M)
  · intro j
    exact ⟨fun n i=>ZZ n i j,A.more g (fun _ h=>h.1 j),fun i p=>l i p j⟩
  intro a q j
  apply vanish (C:=C) cp
  intro ε ep
  have z (i:V) (u:i∈s):Follows A (fun n=>dot (ZZ n (ρρ n i)) a) (dot (M i) a):=
    Borsuk.tot_limit (x:=fun n k=>ZZ n (ρρ n i) k*a k) _
      (fun k=>(l i u k).prod (Follows.fixed A _))
  have k:A.p (fun n=>∀i∈s,Box ε (dot (ZZ n (ρρ n i)) a)):=by
    apply A.every s (fun n i=>Box ε (dot (ZZ n (ρρ n i)) a))
    intro i h
    have e:=z i h ε ep
    rw [q _ h] at e
    apply A.more e
    intro n v
    change Box ε (dot (ZZ n (ρρ n i)) a-0) at v
    rw [show dot (ZZ n (ρρ n i)) a-0=dot (ZZ n (ρρ n i)) a by grind] at v
    exact v
  obtain ⟨n,y,v⟩:=Ultra.exists_at (A.both (b ε ep) k)
  exact y.2.2 a v j

end Foyer
end
end Aperture101.Motion

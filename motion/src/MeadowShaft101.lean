import MeadowRoot101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


def slope (n:Nat) (u:Nat→K) (z:K):K:=
  match n with
  | 0=>0
  | m+1=>stripe m (fun j=>((j+1:Nat):K)*u (j+1)) z

theorem pair_sum (n:Nat) (u v:Nat→K) (z:K):
    stripe n (fun i=>u i+v i) z=stripe n u z+stripe n v z:=by
  induction n generalizing u v with
  | zero=>simp only [stripe];grind
  | succ n ih=>
    simp only [stripe]
    rw [ih (fun i=>u (i+1)) (fun i=>v (i+1))];grind

theorem slope_step (n:Nat) (u:Nat→K) (z:K):
    slope (n+1) u z=stripe n (fun i=>u (i+1)) z+slope n (fun i=>u (i+1)) z*z:=by
  induction n generalizing u with
  | zero=>simp only [stripe,slope];grind
  | succ n ih=>
    simp only [slope,stripe]
    have merge:=(pair_sum n (fun i=>u (i+1+1)) (fun i=>((i+1:Nat):K)*u (i+1+1)) z).symm
    rw [show (fun j=>((j+1+1:Nat):K)*u (j+1+1))=
      (fun i=>u (i+1+1)+((i+1:Nat):K)*u (i+1+1)) by funext i;rw [Semiring.natCast_succ];grind,
      ←merge]
    rw [Semiring.natCast_succ,Semiring.natCast_zero];grind

variable {Y:E→K} {C:Nat→E→K}

theorem Crop.strand (k:Nat) (c:∀j<k,Crop xs n (C j)) (y:Y∈xs):
    Crop xs (n+k) (fun e=>stripe k (fun j=>C j e) (Y e)):=by
  induction k generalizing C with
  | zero=>simp only [stripe];exact .const _
  | succ k ih=>
    simp only [stripe]
    exact ((c _ (by omega)).more (by omega)).plus
      ((ih (C:=fun i=>C (i+1)) (fun _ t=>c _ (by omega))).step y)

theorem Crop.slope (k:Nat) (c:∀j<k,Crop xs n (C j)) (y:Y∈xs):
    Crop xs (n+k) (fun e=>Meadow.slope k (fun j=>C j e) (Y e)):=by
  cases k with
  | zero=>simp only [Meadow.slope];exact .const _
  | succ k=>
    have h:=Crop.strand (C:=fun i x=>C (i+1) x*((i+1:Nat):K)) k
      (fun i t=>(c _ (by omega)).scale _) y
    simp only [Meadow.slope,CommSemiring.mul_comm] at h ⊢
    exact h.more (by omega)

theorem upper_stripe (n:Nat) (u:Nat→K) (z:K):
    stripe (n+1) u z=stripe n u z+u n*z^n:=by
  induction n generalizing u with
  | zero=>simp only [stripe,Semiring.pow_zero];grind
  | succ n ih=>
    rw [stripe,ih];change _ = (u 0+stripe n (fun i=>u (i+1)) z*z)+_
    rw [Semiring.pow_succ];grind

theorem Part.strand (k:Nat) (c:∀j<k,Crop xs n (C j)) (p:0<b) (q:k≤b):
    Part xs Y n b (fun e=>stripe k (fun j=>C j e) (Y e)):=by
  induction k with
  | zero=>simp only [stripe];exact .first p (.const _)
  | succ k ih=>
    simp only [upper_stripe k]
    exact (ih (fun _ t=>c _ (by omega)) (by omega)).add (.term (by omega) (c _ (by omega)))

theorem stripe_bound (p:0<k) (q:k≤b) (c:∀j≤k,Crop xs n (C j))
    (z:∀e,stripe (k+1) (fun j=>C j e) (Y e)=0) (w:∀e,C k e≠0):Bound xs Y b n:=by
  refine ⟨k,p,q,C k,w,c _ (by omega),?_⟩
  rw [show (fun e=>C k e*Y e^k)=(fun e=>0-stripe k (fun j=>C j e) (Y e)) by
    funext e;have u:=z e;rw [upper_stripe] at u;grind]
  exact (Part.strand k (fun _ t=>c _ (by omega)) p (by omega)).neg

open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

theorem Turn.strand {B:Nat→Nat→K} {c d:Nat→K} (h:Follows A s 0) (v:Turn A s U α β)
    (a:∀j<k,Turn A s (fun n=>B n j) (c j) (d j)):
    Turn A s (fun n=>stripe k (B n) (U n)) (stripe k c α)
      (stripe k d α+slope k c α*β):=by
  induction k generalizing B c d with
  | zero=>
    simp only [stripe,slope]
    rw [show 0+0*β=0 by grind]
    exact .fixed _ _ _
  | succ k ih=>
    have p:=(a 0 (by omega)).add ((ih (B:=fun n j=>B n (j+1))
      (c:=fun j=>c (j+1)) (d:=fun j=>d (j+1))
      (fun _ t=>a _ (by omega))).prod v h)
    simp only [slope_step,stripe]
    grind

end
end Array101.Meadow
#print axioms Array101.Meadow.Turn.strand
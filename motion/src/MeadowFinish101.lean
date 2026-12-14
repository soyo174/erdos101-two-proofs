import MeadowKeep101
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


theorem enough {D s N:Nat}
    (u:r^d*q≤4*n) (rp:0<r) (m₀:n^2≤2*D*(bill d m*r^(d+d))*s) (z:s≤q^2)
    (g:2*D*(bill d m*r^(d+d))*N^2<n):N≤q ∧ q^2≤32*D*bill d m*s:=by
  constructor
  · by_cases le:N≤q
    · exact le
    have e:=Nat.le_trans z (Nat.pow_le_pow_left (Nat.le_of_not_ge le) 2)
    have nle:=Nat.le_self_pow (by decide:2≠0) n
    have ed:=Nat.le_trans m₀ (Nat.mul_le_mul_left _ e)
    omega
  have e:=Nat.pow_le_pow_left u 2
  rw [Nat.mul_pow,Nat.mul_pow] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) (Nat.pow_pos (n:=d) rp))
  apply Nat.le_trans e
  apply Nat.le_trans (Nat.mul_le_mul_left _ m₀)
  rw [Nat.pow_add,Nat.pow_two (r^d)];grind


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

theorem refute (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (ham:Borsuk.Ham V K) (R:K) (d m D:Nat): ¬Carrier V R d m D:=by
  intro offer
  obtain ⟨N,_,ε,p,sparse⟩:=avoid_one law cg bar cp R (32*D*bill d m) .A
  obtain ⟨k,l⟩:=bars cp R p
  let r:=2^k
  let T:=2*D*(bill d m*r^(d+d))*N^2
  obtain ⟨s,t,x,y,w,B,raw,n,den,h,q,c,u⟩:=offer (margin_cost d r D) r (T+1)
  obtain ⟨l,j,a,g⟩:=l (s.map x)
  obtain ⟨z,v,δ,f,h₀,w₀,y₀⟩:=compressed cp ham raw h u q (by omega) den (k:=k) rfl c
    (by rw [j]; exact Nat.le_of_lt Nat.lt_two_pow_self) a g
  have e:v.length≤z.length^2:=(Hol.Physical.sides f.gr).2.2
  obtain ⟨n₀,t₀⟩:=enough h₀ (show 0<r from Nat.pow_pos (by decide)) w₀ e (N:=N) n
  have u:=sparse n₀ f δ
  have eq:count v (fun e=> Box ε (x (name .A e)-δ))=v.length:=by
    unfold count
    rw [List.filter_eq_self.mpr (fun e m=>_root_.decide_eq_true (y₀ e m))]
  rw [eq] at u
  exact Nat.not_le_of_lt u t₀

end
end Array101.Meadow
#print axioms Array101.Meadow.refute
import ApertureWide101
/- At each retained mark, an arbitrary incident-label encounter
   controls a full physical interval of marked slopes. -/
namespace Aperture101.Burst
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}


theorem mag_nonneg (a : K) : 0≤rad a := by unfold rad;grind

theorem mag_mul (a b : K) : rad (a*b)=rad a*rad b := by
  have p := OrderedRing.mul_nonneg (mag_nonneg a) (mag_nonneg b)
  have h : rad a*rad b=a*b ∨ rad a*rad b= -(a*b) := by unfold rad;grind
  rcases h with h|h <;> rw [h] at p ⊢ <;> unfold rad <;> grind

theorem scale_down (r : K) (a : 0≤r) (p : 0<T) : ∃u, 0≤u ∧ u*T=r := by
  have e : T⁻¹*T=1 := by grind
  have eq : r*T⁻¹*T=r := by rw [Semiring.mul_assoc,e,Semiring.mul_one]
  exact ⟨r*T⁻¹, cancel p (by grind), eq⟩

theorem offset (top : AtMark s t x y Z R H e) (ft : f∈t)
    (ei : attends e i) (fj : attends f j) (apart : x j-x i≠0) :
    rad (Radar.val Z f (x j)-Radar.val Z e (x j)) =
    rad (cross x y i j-(Z e).1)*rad (x j-x i) := by
  rw [←mag_mul]
  apply congrArg rad
  have p := top.shines e top.mark i ei
  have q := top.shines f ft j fj
  have h : (x j-x i)⁻¹*(x j-x i)=1 := by grind
  unfold cross Radar.val
  have := congrArg (fun t=>(y j-y i)*t) h
  grind

def loops (A N : Nat) := 1024*A^7*N

variable {A N : Nat}

theorem tighten (hp : 0<A) (hn : 0<N) (slope : 0≤r)
    (xsmall : 1≤(N:K)*b) (yexact : a=r*b) :
    ∃ T u : K, 0≤T ∧ 0≤u ∧ 4*(A:K)*A*u≤T ∧
    8*(A:K)*A*A*(2*r)≤T+↑(loops A N)*u ∧ 16*(A:K)*A*T≤a := by
  have pa : (1:K)≤(A:K) := by have := cast_le (K:=K) (show 1≤A by omega); grind
  have pn : (1:K)≤(N:K) := by have := cast_le (K:=K) (show 1≤N by omega); grind
  have p4 : 0<4*(A:K)*A :=
    OrderedRing.mul_pos (by grind) (by grind)
  have p16 : 0<16*(A:K)*A :=
    OrderedRing.mul_pos (by grind) (by grind)
  obtain ⟨u,hu,e⟩ := scale_down r slope
    (OrderedRing.mul_pos (OrderedRing.mul_pos p16 p4) (show 0<(N:K) by grind))
  have pt := OrderedRing.mul_nonneg (Std.le_of_lt p4) hu
  refine ⟨_,u,pt,hu,Std.le_refl _,?_,?_⟩
  · suffices 8*(A:K)*A*A*(2*r)=↑(loops A N)*u by grind
    unfold loops
    rw [Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_pow,←e]
    grind
  · exact cancel (show 0<(N:K) by grind) (by
      have := OrderedRing.mul_le_mul_of_nonneg_left xsmall slope
      rw [yexact];grind)


theorem AtMark.reach (top : AtMark s t x y Z (A:K) H e)
    (hp : 0<A) (hn : 0<N) (ft : f∈t)
    (ei : attends e i) (fj : attends f j) (sg : Sign σ)
    (apart : 1≤(N:K)*rad (x j-x i)) :
    sweepCount t Z e i σ (2*rad (cross x y i j-(Z e).1)) ≤
    price H (loops A N)*Radar.dist s x y Z e f := by
  have nz : x j-x i≠0 := by
    intro h;rw [h] at apart
    have z : rad (0:K)=0 := by unfold rad;grind
    rw [z] at apart; grind
  obtain ⟨T,u,pt,pu,q,l,b⟩ := tighten hp hn (mag_nonneg _) apart (offset top ft ei fj nz)
  obtain ⟨τ,st,c⟩ := top.sparse pt (incident_mem top.graph ft fj) b
  have p' := mag_nonneg (cross x y i j-(Z e).1)
  exact Nat.le_trans (top.double sg st ei (by grind) pu q l) (Nat.mul_le_mul_left _ c)

end
end Aperture101.Burst

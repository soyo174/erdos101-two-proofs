import ApertureRelay101
/- A genuinely contracting loop with no preliminary narrowing of the angle bands. -/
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

theorem ratio_loop {a b c d R r t:K} (ab : a+1≤b) (bc : b+1≤c) (cd : c+1≤d)
    (A : -R≤a) (D : d≤R) (t0 : 0≤t) (small : 4*R*R*t≤r) :
    ∃p q:K, (∀x, d≤x → Travel (1*(x-a)) (x-b) p) ∧
      (∀x, b+1≤x → x≤c → Travel (1*(x-b)) (x-a) q) ∧ q*(p*(r+t))≤r := by
  have db : 0<d-b := by grind
  have ca : 0<c-a := by grind
  let p := (d-a)*(d-b)⁻¹
  let q := (c-b)*(c-a)⁻¹
  have pv : p*(d-b)=d-a := by unfold p;grind
  have qv : q*(c-a)=c-b := by unfold q;grind
  refine ⟨p,q,?_,?_,?_⟩
  · intro x dx
    refine .inl ⟨by grind,by grind,?_⟩
    apply cancel db
    have z := OrderedRing.mul_nonneg (show 0≤x-d by grind) (show 0≤b-a by grind)
    have m := congrArg (fun u=>u*(x-b)) pv
    grind
  · intro x bx xc
    refine .inl ⟨by grind,by grind,?_⟩
    apply cancel ca
    have z := OrderedRing.mul_nonneg (show 0≤c-x by grind) (show 0≤b-a by grind)
    have m := congrArg (fun u=>u*(x-a)) qv
    grind
  · apply cancel (OrderedRing.mul_pos db ca)
    have uv : (d-a)*(c-b) ≤ 4*R*R := by
      have a' := OrderedRing.mul_le_mul_of_nonneg_right (show d-a ≤ 2*R by grind)
        (show 0≤c-b by grind)
      have b' := OrderedRing.mul_le_mul_of_nonneg_left (show c-b ≤ 2*R by grind)
        (show 0≤2*R by grind)
      grind
    have gain : 1≤(b-a)*(d-c) := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤b-a by grind) (show 0≤d-c by grind)
      grind
    have bnd := OrderedRing.mul_le_mul_of_nonneg_right uv t0
    have r0 := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show 0≤d-a by grind) (show 0≤c-b by grind)) t0
    have step := OrderedRing.mul_le_mul_of_nonneg_right gain (show 0≤r by grind)
    have eq : q*(p*(r+t))*((d-b)*(c-a))=(d-a)*(c-b)*(r+t) := by
      rw [←pv,←qv];grind
    grind

theorem AtMark.gaps (top : AtMark s t x y Z R H e) (ft : f∈t) :
    x e.a+1≤x f.b ∧ x e.b+1≤x f.c ∧ x e.c+1≤x f.d ∧
    x e.a+1≤x f.c ∧ x e.b+1≤x f.d ∧ x e.a+1≤x f.d := by
  have m := top.gap e top.mark f ft
  have n := top.gap e top.mark e top.mark
  simp only [dots] at m n;grind

theorem AtMark.contract (top : AtMark s t x y Z R H e) (sg : Sign σ)
    (u0 : 0≤u) (small : 4*R*R*u≤r) :
    sweepCount t Z e e.a σ (r+u) ≤ H*H*sweepCount t Z e e.a σ r := by
  have ne : t≠[] := fun h=>List.not_mem_nil (h ▸ top.mark)
  obtain ⟨c,hc,hi⟩ := Radar.high ne (fun f=>x f.c)
  obtain ⟨d,hd,lo⟩ := Radar.high ne (fun f=> -x f.d)
  have ab := (top.gaps top.mark).1
  have bc := (top.gaps hc).2.1
  have cd : x c.c+1≤x d.d := (top.gap _ hc _ hd).2.2
  have a := top.box _ (top.graph.g.vertices _ top.mark).1
  have b := top.box _ (top.graph.g.vertices _ hd).2.2.2
  obtain ⟨p,q,pv,qv,w⟩ := ratio_loop ab bc cd a.1 b.2 u0 small
  have f := top.relay (i:=e.a) (k:=e.b) (.inl rfl) (.inr (.inl rfl))
    Quad.d 1 (T:=p) (fun _ _=>.inr (.inr (.inr rfl)))
    (fun f hf=>⟨by have := top.gaps hf;grind,pv _ (by have := lo f hf;grind)⟩)
    (σ:=σ) (by rwa [Semiring.one_mul]) (r+u)
  have g := top.relay (i:=e.b) (k:=e.a) (.inr (.inl rfl)) (.inl rfl)
    Quad.c 1 (T:=q) (fun _ _=>.inr (.inr (.inl rfl)))
    (fun f hf=>⟨by have := top.gaps hf;grind,qv _ (top.gaps hf).2.1 (hi _ hf)⟩)
    (σ:=σ) (by rwa [Semiring.one_mul]) (p*(r+u))
  rw [Semiring.one_mul] at f g
  rw [Nat.mul_assoc]
  exact Nat.le_trans f (Nat.mul_le_mul_left _ (Nat.le_trans g
    (Nat.mul_le_mul_left _ (beam_mono top.graph.nd Z e _ _ w))))


theorem AtMark.iterate (top : AtMark s t x y Z R H e) (sg : Sign σ)
    (u0 : 0≤u) (small : 4*R*R*u≤r) (m : Nat) :
    sweepCount t Z e e.a σ (r+(m:K)*u) ≤ (H*H)^m*sweepCount t Z e e.a σ r := by
  induction m with
  | zero => rw [Nat.pow_zero,Nat.one_mul];congr 1;grind
  | succ m ih =>
    have a : 0≤(m:K) := by have := Variation.cast_le (K:=K) (Nat.zero_le m);grind
    have b := OrderedRing.mul_nonneg a u0
    have c := top.contract sg u0 (r:=r+(m:K)*u) (by grind)
    rw [show r+((m+1:Nat):K)*u=r+(m:K)*u+u by grind,Nat.pow_succ,
      Nat.mul_comm ((H*H)^m),Nat.mul_assoc]
    exact Nat.le_trans c (Nat.mul_le_mul_left _ ih)

end
end Aperture101.Burst

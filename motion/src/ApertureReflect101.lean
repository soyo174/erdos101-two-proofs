import ApertureRatioGate101
/- Reversal via an interposed band then an outer band. -/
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

theorem Sign.neg (sg : Sign σ) : Sign (-σ) := by unfold Sign at *;grind

theorem AtMark.via_outer (top : AtMark s t x y Z R H e) (sg : Sign σ) (hi : attends e i)
    (a : ∀ f∈t, x i+1≤x f.d) (r : K) :
    sweepCount t Z e i σ r ≤ H*sweepCount t Z e e.a σ (2*R*r) := by
  have out (f : Quad V) (hf : f∈t) :
      x f.d ≠ x i ∧ Travel (1*(x f.d-x i)) (x f.d-x e.a) (2*R) := by
    have ai := a _ hf
    have b := top.gaps hf
    have p := top.box _ (incident_mem top.graph top.mark hi)
    have q := top.box _ (top.graph.g.vertices _ hf).2.2.2
    have rp := top.size
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤x f.d-x e.a by grind)
      (show 0≤2*R by grind)
    unfold Travel Box at *;grind
  have m := top.relay hi (.inl rfl) Quad.d 1
    (fun _ _=>.inr (.inr (.inr rfl))) out (σ:=σ) (by rwa [Semiring.one_mul]) r
  rw [Semiring.one_mul] at m
  exact m

theorem AtMark.via_inner (top : AtMark s t x y Z R H e) (sg : Sign σ) (r : K) :
    sweepCount t Z e e.d σ r ≤ H*sweepCount t Z e e.a (-σ) (2*R*r) := by
  have out (f : Quad V) (hf : f∈t) :
      x f.b≠x e.d ∧ Travel (-1*(x f.b-x e.d)) (x f.b-x e.a) (2*R) := by
    have b := top.gaps hf
    have k := top.gap _ hf _ top.mark
    have a := top.gaps top.mark
    simp only [dots] at k
    have p := top.box _ (top.graph.g.vertices _ top.mark).2.2.2
    have q := top.box _ (top.graph.g.vertices _ hf).2.1
    have rp := top.size
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤x f.b-x e.a by grind)
      (show 0≤2*R by grind)
    unfold Travel Box at *;grind
  have m := top.relay (.inr (.inr (.inr rfl))) (.inl rfl) Quad.b (-1)
    (fun _ _=>.inr (.inl rfl)) out (σ:=σ) (by rw [show -1*σ = -σ by grind];exact sg.neg) r
  rw [show -1*σ = -σ by grind] at m
  exact m

theorem AtMark.reverse (top : AtMark s t x y Z R H e) (sg : Sign σ) (r : K) :
    sweepCount t Z e e.a σ r ≤
      H*H*sweepCount t Z e e.a (-σ) (2*R*(2*R*r)) := by
  have out (f : Quad V) (hf : f∈t) :
      x f.b≠x e.a ∧ Travel (-1*(x f.b-x e.a)) (x f.b-x e.c) (2*R) := by
    have b := top.gaps hf
    have k : x f.b+1≤x e.c := (top.gap _ hf _ top.mark).2.1
    have p := top.box _ (top.graph.g.vertices _ top.mark).1
    have q := top.box _ (top.graph.g.vertices _ hf).2.1
    have rp := top.size
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤x e.c-x f.b by grind) (show 0≤2*R by grind)
    unfold Travel Box at *;grind
  have m := top.relay (.inl rfl) (.inr (.inr (.inl rfl))) Quad.b (-1)
    (fun _ _=>.inr (.inl rfl)) out (σ:=σ) (by rw [show -1*σ = -σ by grind];exact sg.neg) r
  rw [show -1*σ = -σ by grind] at m
  have p := top.via_outer sg.neg (i:=e.c) (.inr (.inr (.inl rfl)))
    (fun _ hf=>(top.gaps hf).2.2.1) (2*R*r)
  rw [Nat.mul_assoc]
  exact Nat.le_trans m (Nat.mul_le_mul_left _ p)


theorem AtMark.align (top : AtMark s t x y Z R H e) (sg : Sign σ) (st : Sign τ)
    (p : 0≤r) :
    sweepCount t Z e e.a σ r ≤ H*H*sweepCount t Z e e.a τ (2*R*(2*R*r)) := by
  by_cases m : τ= -σ
  · rw [m];exact top.reverse sg r
  have w : τ=σ := by unfold Sign at *;grind
  rw [w]
  have q := top.size
  have a : r ≤ 2*R*r := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤2*R by grind) p;grind
  have b := OrderedRing.mul_le_mul_of_nonneg_left a (show 0≤2*R by grind)
  exact Nat.le_trans (beam_mono top.graph.nd Z _ _ _ (Std.le_trans a b))
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos top.cost top.cost))

theorem AtMark.center (top : AtMark s t x y Z R H e) (sg : Sign σ) (st : Sign τ)
    (hi : attends e i) (p : 0≤r) :
    sweepCount t Z e i σ r ≤ H*(H*H)*sweepCount t Z e e.a τ (8*R*R*R*r) := by
  have q := top.size
  have a : 0≤2*R*r := OrderedRing.mul_nonneg (by grind) p
  rw [show 8*R*R*R*r=2*R*(2*R*(2*R*r)) by grind,Nat.mul_assoc]
  rcases hi with rfl|rfl|rfl|rfl
  · exact Nat.le_trans (top.via_outer sg (.inl rfl)
      (fun _ hf=>(top.gaps hf).2.2.2.2.2) r)
      (Nat.mul_le_mul_left _ (top.align sg st a))
  · exact Nat.le_trans (top.via_outer sg (.inr (.inl rfl))
      (fun _ hf=>(top.gaps hf).2.2.2.2.1) r)
      (Nat.mul_le_mul_left _ (top.align sg st a))
  · exact Nat.le_trans (top.via_outer sg (.inr (.inr (.inl rfl)))
      (fun _ hf=>(top.gaps hf).2.2.1) r)
      (Nat.mul_le_mul_left _ (top.align sg st a))
  · exact Nat.le_trans (top.via_inner sg r)
      (Nat.mul_le_mul_left _ (top.align sg.neg st a))

def price (H m : Nat) := H*(H*H)*(H*H)^m

theorem AtMark.double (top : AtMark s t x y Z R H e) (sg : Sign σ) (st : Sign τ)
    (hi : attends e i) (p : 0≤r) (q : 0≤u)
    (start : 4*R*R*u≤T) (end' : 8*R*R*R*r≤T+(m:K)*u) :
    sweepCount t Z e i σ r ≤ price H m*sweepCount t Z e e.a τ T := by
  unfold price;rw [Nat.mul_assoc (H*(H*H))]
  exact Nat.le_trans (top.center sg st hi p) (Nat.mul_le_mul_left _
    (Nat.le_trans (beam_mono top.graph.nd Z e _ _ end') (top.iterate st q start m)))

end
end Aperture101.Burst

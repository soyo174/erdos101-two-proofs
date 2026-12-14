import PaletteSamples101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
variable {L F U B : List (Quad V)} {h : Quad V→K} {δ d:K}

theorem radius_bound (ar : Arena s t x y Z A H)
    (m : f∈t) (g : ClosePair Z e f r)
    (mi : attends f i) :
    residual x y Z e i ≤ ((A:K)+1)*r := by
  have b := ar.box _ (incident_mem ar.graph m mi)
  have z := ar.shines _ m _ mi
  have u := Box.prod b g.1
  have v := g.2
  unfold Box at u v
  unfold residual Radar.val rad
  grind

theorem drift_bound (ar : Arena s t x y Z A H)
    (m : f∈t) (pr:0≤r)
    (hit : ∀i, attends f i → residual x y Z e i≤r) :
    ClosePair Z e f (2*((A:K)+1)*r) := by
  have ai : attends f f.a := .inl rfl
  have bi : attends f f.b := .inr (.inl rfl)
  have gap : x f.a+1≤x f.b := (ar.gap f m f m).1
  have qa := hit _ ai
  have qb := hit _ bi
  have za := ar.shines _ m _ ai
  have zb := ar.shines _ m _ bi
  have slope : Box (2*r) ((Z f).1-(Z e).1) := by
    have a : rad ((Z f).1-(Z e).1) * rad (x f.b-x f.a) ≤ 2*r := by
      rw [←mag_mul]
      unfold residual Radar.val rad at qa qb
      unfold rad
      grind
    have q := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1≤rad (x f.b-x f.a) by unfold rad;grind)
      (mag_nonneg ((Z f).1-(Z e).1))
    have b : rad ((Z f).1-(Z e).1) ≤ 2*r := by grind
    unfold rad at b
    unfold Box
    grind
  have b := ar.box _ (incident_mem ar.graph m ai)
  have u := Box.prod slope b
  have l := cast_le (K:=K) (Nat.zero_le A)
  have p := OrderedRing.mul_nonneg (show 0≤(A:K) by grind) pr
  unfold residual Radar.val rad at qa
  unfold Box at u slope
  unfold ClosePair Box
  grind

def pulse (A N : Nat) := 2*(A+1)*(A+1)*N

/-- Uniform physical contraction of every small integer-stamp window
inside a dense sheet. J (here N) is an arbitrary requested magnification. -/
theorem contract (ar : Arena s t x y Z A H) (thin : ThinLines s (point x y))
    (ok : ∀g∈P, AtMark s t x y Z (A:K) H g) (ep : e∈P)
    (fp : f∈P) (pn : 0<N) (pd : 0≤d)
    (bound : ∀g∈P,ClosePair Z e g d)
    (large : curtain A H (pulse A N) k < (support s P).length)
    (near : Near k (stamp s t x y (Z e)) (stamp s t x y (Z f))) :
    Box d ((N:K)*((Z f).1-(Z e).1)) ∧ Box d ((N:K)*((Z f).2-(Z e).2)) := by
  have npos : 0<pulse A N := by
    unfold pulse
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) pn
  obtain ⟨r,pr,load,hit⟩ := buffer thin (ok _ ep) ok ep ar.size npos k
  have fee : 2*((pulse A N:K)*r) < ((A:K)+1)*d := by
    apply Std.not_le.mp
    intro n
    have p : support s P ⊆ shadow s x y Z e (2*((pulse A N:K)*r)) := by
      intro i m
      obtain ⟨hi,g,b,v⟩ := mem.mp m
      exact mem.mpr ⟨hi,Std.le_trans (radius_bound ar (ok _ b).mark (bound _ b) v) n⟩
    exact Nat.not_le_of_lt large (Nat.le_trans ((cell ar.graph.nv).length_le_of_subset p) load)
  have nnon : 0≤(N:K) := by have := cast_le (K:=K) (Nat.zero_le N);grind
  have ann : 0≤(A:K) := by have := cast_le (K:=K) (Nat.zero_le A);grind
  have cost : (N:K)*(2*((A:K)+1)*r) ≤ d := by
    have p : 0<(A:K)+1 := by grind
    apply cancel p
    have nd := OrderedRing.mul_nonneg (Std.le_of_lt p) pd
    unfold pulse at fee
    simp only [Semiring.natCast_mul,Semiring.natCast_add] at fee
    grind
  have q := drift_bound ar (ok _ fp).mark pr (hit f fp near)
  have z : Box (N:K) (N:K) := by unfold Box;grind
  exact ⟨(z.prod q.1).widen cost,(z.prod q.2).widen cost⟩

theorem Edge.ceil (ar : Arena s t x y Z A H) (edge : Edge s x y Z k e r)
    (p : P.Sublist t) (diam : ∀g∈P,ClosePair Z f g d)
    (many : k≤(support s P).length) (close : ClosePair Z e f (2*(δ*r)))
    (b : 2*(flap A:K)*δ≤1) (pr:0<r) :
    r ≤ 2*((A:K)+1)*d := by
  have load : r ≤ ((A:K)+1)*d+(flap A:K)*(δ*r) := by
    refine edge.2 _ (Nat.le_trans many ((cell ar.graph.nv).length_le_of_subset ?_))
    intro i m
    obtain ⟨u,g,v,q⟩ := mem.mp m
    have op := radius_bound ar (p.subset v) (diam g v) q
    have q₁ := Box.prod close.1 (ar.box i u)
    have q₂ := close.2
    refine mem.mpr ⟨u,?_⟩
    unfold residual rad Radar.val at op ⊢
    unfold Box at q₁ q₂
    unfold flap
    rw [Semiring.natCast_mul,Semiring.natCast_add]
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right b (Std.le_of_lt pr)
  grind

/-- Freeze the normalized child height on a tile by the affine
interpolant at one arbitrary retained mark of the tile. -/
theorem flatten (ar : Arena s t x y Z A H) (edge : Edge s x y Z k e r)
    (p : P.Sublist t) (diam : ∀g∈P,ClosePair Z f g d)
    (many : k≤(support s P).length) (close : ClosePair Z e f (2*(δ*r)))
    (b : 2*(flap A:K)*δ≤1) (pr:0<r) (pd : 0<d) (pδ : 0<δ)
    (m : z∈P) (near : ClosePair Z e z (2*(δ*r))) (ip : attends z i)
    {Y u v : K} (relation : y i-Radar.val Z f (x i)=d*(Y-(u*x i+v))) :
    Box (8*((A:K)+1)*((A:K)+1)*δ) (Y-(u*x i+v)) := by
  have c := edge.ceil ar p diam many close b pr
  have u₀ := close.1
  have u₁ := close.2
  have v₀ := near.1
  have v₁ := near.2
  have d' : ClosePair Z f z (4*(δ*r)) := by
    unfold ClosePair
    unfold Box at *
    grind
  have y' := radius_bound ar (p.subset m) d' ip
  have a : 0≤(A:K) := by have := cast_le (K:=K) (Nat.zero_le A);grind
  have bill := OrderedRing.mul_le_mul_of_nonneg_left c
    (OrderedRing.mul_nonneg (show 0≤(A:K)+1 by grind) (Std.le_of_lt pδ))
  unfold residual rad at y'
  rw [relation] at y'
  unfold Box
  exact ⟨cancel pd (by grind),cancel pd (by grind)⟩

theorem radial.short (h:radial A δ) : 2*(flap A:K)*δ ≤ 1 := by
  have a := cast_le (K:=K) (Nat.zero_le A)
  have c := cast_le (K:=K) (Nat.zero_le (flap A))
  have n := OrderedRing.mul_nonneg (show 0≤(flap A:K) by grind) (Std.le_of_lt h.1)
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (show (2:K)≤2*(2+8*(A:K)*1) by grind) n
  have := h.2.2
  grind

def tailBox (R ε : K) := (2*R+1)*ε

def ballotBox (R ε : K) := 3*tailBox R ε

/-- A linear form controlled at two separated abscissae controls both
its coefficients, uniformly even if the abscissae become infinitesimal
relative to the original physical height. -/
theorem two_samples {v w α β ε:K} (hr : 1≤R) (ab : α+1≤β) (b:Box R α)
    (left:Box ε (v+w*α)) (right:Box ε (v+w*β)) :
    Box (tailBox R ε) v ∧ Box (tailBox R ε) w := by
  have p : 0≤ε := by unfold Box at left;grind
  have q : 1≤R → Box (tailBox R ε) v ∧ Box (tailBox R ε) w := by
    intro h
    have g : rad w * rad (β-α) ≤ 2*ε := by
      rw [←mag_mul]
      unfold rad
      unfold Box at left right
      grind
    have x := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1≤rad (β-α) by unfold rad;grind) (mag_nonneg w)
    have k : Box (2*ε) w := by unfold Box rad at *;grind
    have j := k.prod b
    have u := OrderedRing.mul_le_mul_of_nonneg_right h p
    unfold Box tailBox at *
    grind
  exact q hr

theorem ends {s t σ τ u v w ζ : K} (hi:Box 1 s) (hj:Box 1 t)
    (big : 1≤rad (s-σ) ∨ 1≤rad (t-τ))
    (e : Box ζ (u+w*s)) (f : Box ζ (v+w*t))
    (g : Box ζ (u+w*σ)) (i : Box ζ (v+w*τ)) :
    Box (3*ζ) u ∧ Box (3*ζ) v ∧ Box (3*ζ) w := by
  have lo : 0≤ζ := by unfold Box at e; grind
  have k : Box (2*ζ) w := by
    have paid (a b c:K) (d:1≤rad (a-b)) (p:Box ζ (c+w*a)) (q:Box ζ (c+w*b)) :
        Box (2*ζ) w := by
      have f : rad w*rad (a-b)≤2*ζ := by
        rw [←mag_mul];unfold rad;unfold Box at p q;grind
      have := OrderedRing.mul_le_mul_of_nonneg_left d (mag_nonneg w)
      unfold Box
      unfold rad at *
      grind
    exact big.elim (fun d=>paid _ _ _ d e g) (fun d=>paid _ _ _ d f i)
  have s' := k.prod hi
  have t' := k.prod hj
  unfold Box at *
  grind

theorem uniform_inverse {Y:V→K} {W:Quad V→K×K} {u v w ε : K}
    (ar : Arena s t x y Z A H) (p:P.Sublist t) (m:e∈P) (n:f∈P)
    (unit : Box 1 (W e).1 ∧ Box 1 (W e).2)
    (wide : 1≤rad ((W e).1-(W f).1) ∨ 1≤rad ((W e).2-(W f).2))
    (chart : ∀e∈P,∀i,attends e i → Y i=Radar.val W e (x i))
    (small : ∀i∈support s P, Box ε (u+v*x i+w*Y i)) :
    Box (ballotBox (A:K) ε) u ∧ Box (ballotBox (A:K) ε) v ∧ Box (ballotBox (A:K) ε) w := by
  have h (g) (mg:g∈P) :
      Box (tailBox (A:K) ε) (u+w*(W g).2) ∧ Box (tailBox (A:K) ε) (v+w*(W g).1) := by
    have l (i) (hi:attends g i) :
        Box ε (u+w*(W g).2+(v+w*(W g).1)*x i) := by
      have s' := small i (mem.mpr ⟨incident_mem ar.graph (p.subset mg) hi,g,mg,hi⟩)
      rw [chart _ mg _ hi] at s'
      unfold Radar.val at s'
      grind
    have ap : attends g g.a := .inl rfl
    exact two_samples (by have := cast_le (K:=K) ar.size;grind)
      ((ar.gap _ (p.subset mg) _ (p.subset mg)).1)
      (ar.box _ (incident_mem ar.graph (p.subset mg) ap))
      (l _ ap) (l _ (.inr (.inl rfl)))
  obtain ⟨m₀,m₁⟩ := h _ m
  obtain ⟨n₀,n₁⟩ := h _ n
  exact ends unit.2 unit.1 wide.symm m₀ m₁ n₀ n₁

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.contract
#print axioms Aperture101.Burst.Meter.flatten
#print axioms Aperture101.Burst.Meter.uniform_inverse
import PaletteKernel101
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

/-- Number of slots lower/upper bounded by the two closed constraints. -/
private theorem slot_exists (p : 0<a) (u : 0≤b) (l : b ≤ (m:K)*a) :
    ∃j:Nat,j≤m ∧ (j:K)*a ≤ b ∧ b < (j:K)*a+a := by
  induction m with
  | zero => exact ⟨0,by grind⟩
  | succ m ih =>
    by_cases q : b < (m:K)*a
    · obtain ⟨j,h,d,b'⟩ := ih (Std.le_of_lt q)
      exact ⟨j,by omega,d,b'⟩
    · rw [Semiring.natCast_add] at l
      by_cases z : b < (m:K)*a+a
      · exact ⟨m,by omega,by grind,z⟩
      · exact ⟨m+1,by rw [Semiring.natCast_add];grind⟩

private theorem bins (p : 0<a) (m : Nat) :
    ∃code : K → Nat, (∀u, Box ((m:K)*a) u → code u≤2*m) ∧
      ∀u v, Box ((m:K)*a) u → Box ((m:K)*a) v → code u = code v → Box a (u-v) := by
  have cover (u : K) : ∃j:Nat, Box ((m:K)*a) u → j≤2*m ∧
      (j:K)*a ≤ u+(m:K)*a ∧ u+(m:K)*a < (j:K)*a+a := by
    by_cases d : Box ((m:K)*a) u
    · unfold Box at d
      obtain ⟨j,q⟩ := slot_exists (m:=2*m) (b:=u+(m:K)*a) p (by grind)
        (by rw [Semiring.natCast_mul];grind)
      exact ⟨j,fun _=>q⟩
    exact ⟨0,fun h=>False.elim (d h)⟩
  refine ⟨fun u=>choose (cover u),fun u m=>(choose_spec (cover u) m).1,?_⟩
  intro u v hu hv eq
  have x := (choose_spec (cover u) hu).2
  have y := (choose_spec (cover v) hv).2
  change choose (cover u) = choose (cover v) at eq
  rw [eq] at x
  unfold Box
  grind

private theorem two_bins {W : Type} {L : List W} (nd : L.Nodup)
    (c d : W→K) (m n : Nat) (p : 0<a)
    (reg : ∀w∈L,Box ((m:K)*a) (c w) ∧ Box ((n:K)*a) (d w))
    (sep : ∀w∈L,∀v∈L,Box a (c w-c v) → Box a (d w-d v) → w=v) :
    L.length≤(2*m+1)*(2*n+1) := by
  obtain ⟨u,uv,up⟩ := bins p m
  obtain ⟨v,vv,vp⟩ := bins p n
  let tiles := (List.range (2*m+1)).flatMap fun i=>(List.range (2*n+1)).map fun j=>(i,j)
  have size : tiles.length=(2*m+1)*(2*n+1) := by
    have aux (l : List Nat) :
        (l.flatMap fun i=>(List.range (2*n+1)).map fun j=>(i,j)).length=l.length*(2*n+1) := by
      induction l with
      | nil=>simp
      | cons i l ih => rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
          List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact (aux _).trans (by rw [List.length_range])
  rw [←size]
  refine fit (f:=fun w=>(u (c w),v (d w))) nd ?_ ?_
  · intro w h
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (uv _ (reg _ h).1)),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (vv _ (reg _ h).2)), rfl⟩⟩
  intro w h w' h' e
  exact sep _ h _ h' (up _ _ (reg _ h).1 (reg _ h').1 (congrArg Prod.fst e))
    (vp _ _ (reg _ h).2 (reg _ h').2 (congrArg Prod.snd e))

/-- A closed k-th residual collar. -/
def Edge (s : List V) (x y : V→K) (Z : Quad V→K×K)
    (k : Nat) (e : Quad V) (h : K) :=
  k ≤ (shadow s x y Z e h).length ∧
  ∀u:K, k ≤ (shadow s x y Z e u).length → h ≤ u

theorem Edge.shift {a b d : K} (he : Edge s x y Z k e a)
    (hf : Edge s x y Z k f b) (nd : s.Nodup)
    (l : ∀i∈s, Box d (Radar.val Z f (x i) - Radar.val Z e (x i))) :
    b≤a+d := by
  refine hf.2 _ (Nat.le_trans he.1 ((cell nd).length_le_of_subset ?_))
  intro i m
  obtain ⟨q,h⟩ := mem.mp m
  have w := l i q
  refine mem.mpr ⟨q,?_⟩
  unfold Box at w
  unfold residual rad at *
  grind

theorem aperture (g : 1≤R * rad (x j-x i)) (pr : 0≤R)
    (a : residual x y Z e i ≤ u) (b : residual x y Z f i ≤ u)
    (c : residual x y Z e j ≤ u) (d : residual x y Z f j ≤ u) :
    Box (4*R*u) ((Z f).1-(Z e).1) := by
  have h : rad ((Z f).1-(Z e).1) * rad (x j-x i) ≤ 4*u := by
    rw [←mag_mul]
    unfold residual Radar.val rad at a b c d
    unfold rad
    grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left g (mag_nonneg ((Z f).1-(Z e).1))
  have n := OrderedRing.mul_le_mul_of_nonneg_left h pr
  have l : rad ((Z f).1-(Z e).1) ≤ 4*R*u := by grind
  unfold Box
  unfold rad at l
  grind

theorem Edge.compare {a b w N₀ W δ : K}
    (he : Edge s x y Z k e a) (hf : Edge s x y Z k f b)
    (nd : s.Nodup) (box : ∀l∈s,Box R (x l)) (hi : i∈s)
    (g : 1≤N₀*rad (x j-x i)) (pn : 0≤N₀) (pa : 0≤a)
    (pw : w = W*(δ*a)) (budget : 2*(2+8*R*N₀)*W*δ ≤ 1)
    (ei : residual x y Z e i ≤ w) (fi : residual x y Z f i ≤ w)
    (ej : residual x y Z e j ≤ w) (fj : residual x y Z f j ≤ w) :
    a ≤ 2*b := by
  have sl := aperture g pn ei fi ej fj
  have cost := OrderedRing.mul_le_mul_of_nonneg_right budget pa
  have q := hf.shift (d:=(2+8*R*N₀)*w) he nd (by
    intro l hl
    have p : Box (2*R) (x l-x i) := by
      have := box _ hi
      have := box _ hl
      unfold Box at *
      grind
    have v := Box.prod sl p
    unfold residual Radar.val rad at ei fi
    unfold Box at v ⊢
    unfold Radar.val
    grind)
  rw [pw] at q
  grind

def Split (B : List (Quad V)) (Z : Quad V→K×K) (r : Quad V→K) :=
  ∀e∈B,∀f∈B, Box (r e+r f) ((Z f).1-(Z e).1) →
    Box (r e+r f) ((Z f).2-(Z e).2) → e=f

def strips (A W : Nat) := (8*W*(A+1)+1)*(2*W*(A+1)+1)

theorem pack {B : List (Quad V)} {h : Quad V→K} {δ:K} {W : Nat}
    (nd : s.Nodup) (box : ∀l∈s,Box (A:K) (x l)) (hi : i∈s)
    (pn : 0<N) (g : 1≤(N:K)*rad (x j-x i))
    (pos : 0<δ) (budget : 2*(2+8*(A:K)*(N:K))*(W:K)*δ ≤ 1)
    (dis : Split B Z (fun e=>δ*h e)) (clean : B.Nodup)
    (wed : ∀e∈B,Edge s x y Z k e (h e) ∧ 0<h e)
    (touch : ∀e∈B, residual x y Z e i ≤ (W:K)*(δ*h e) ∧
      residual x y Z e j ≤ (W:K)*(δ*h e)) :
    B.length ≤ strips A W * N := by
  by_cases empty : B=[]
  · simp [empty]
  obtain ⟨e,m,q⟩ := Radar.high empty h
  have an : 0≤(A:K) := by have := cast_le (K:=K) (Nat.zero_le A);grind
  have wn : 0≤(W:K) := by have := cast_le (K:=K) (Nat.zero_le W);grind
  have nn : 0≤(N:K) := by have := cast_le (K:=K) (Nat.zero_le N);grind
  let w := (W:K)*(δ*h e)
  have band (f) (mf : f∈B) :
      residual x y Z f i ≤ w ∧ residual x y Z f j ≤ w := by
    have step : (W:K)*(δ*h f) ≤ w :=
      OrderedRing.mul_le_mul_of_nonneg_left
        (OrderedRing.mul_le_mul_of_nonneg_left (q f mf) (Std.le_of_lt pos)) wn
    exact ⟨Std.le_trans (touch _ mf).1 step,Std.le_trans (touch _ mf).2 step⟩
  have compare (f) (mf : f∈B) : δ*h e ≤ 2*(δ*h f) := by
    have b := Edge.compare (wed _ m).1 (wed _ mf).1 nd box hi g nn
      (Std.le_of_lt (wed _ m).2) rfl budget (touch _ m).1 (band _ mf).1
      (touch _ m).2 (band _ mf).2
    have := OrderedRing.mul_le_mul_of_nonneg_left b (Std.le_of_lt pos)
    grind
  have p := OrderedRing.mul_pos pos (wed _ m).2
  obtain ⟨a,hp,eq⟩ := scale_down (δ*h e) (Std.le_of_lt p)
    (show 0<(A:K)+1 by grind)
  have pp : 0<a := by
    have ne : a≠0 := by intro z;rw [z] at eq;grind
    grind
  let c := fun f => (Z f).1-(Z e).1
  let d := fun f => y i-Radar.val Z f (x i)
  refine Nat.le_trans (two_bins clean c d (4*W*(A+1)*N) (W*(A+1)) pp ?_ ?_) ?_
  · intro f mf
    have q₁ := aperture g nn (band _ m).1 (band _ mf).1 (band _ m).2 (band _ mf).2
    have q₂ : Box w (d f) := by
      have z := (band _ mf).1
      unfold residual rad at z
      unfold d Box
      grind
    have q₃ := congrArg (fun a=>(W:K)*a) eq
    have q₄ := congrArg (fun a=>4*(N:K)*(W:K)*a) eq
    simp only [Semiring.natCast_mul,Semiring.natCast_add]
    unfold c
    unfold w at *
    grind
  · intro f mf l ml h₀ h₁
    have u := compare _ mf
    have v := compare _ ml
    have c₀ : Box a ((Z l).1-(Z f).1) := by unfold c Box at *;grind
    have c₁ := Box.prod c₀ (box _ hi)
    have c₂ := OrderedRing.mul_nonneg hp an
    apply dis f mf l ml
    · unfold Box at c₀ ⊢
      grind
    unfold d Radar.val Box at h₁
    unfold Box at c₁ ⊢
    grind
  · unfold strips
    rw [← Nat.mul_assoc 2,show 2*(4*W*(A+1))=8*W*(A+1) by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]]
    rw [Nat.mul_right_comm (8*W*(A+1)+1) _ N,Nat.add_mul (8*W*(A+1)) 1 N,Nat.one_mul, Nat.mul_assoc 2 W]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) pn)

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.pack
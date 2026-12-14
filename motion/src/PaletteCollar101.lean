import PaletteMeter101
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

def residual (x y : V → K) (Z : Quad V → K×K) (e : Quad V) (i : V) :=
  rad (y i - Radar.val Z e (x i))

def shadow (s : List V) (x y : V → K) (Z : Quad V → K×K) (e : Quad V) (r : K) :=
  part s fun i=>residual x y Z e i ≤ r

def curtain (A H N k : Nat) := 4*(H*(price H (loops A N)*(k+4)))

theorem pay_star (top : AtMark s t x y Z R H e) (hi : attends e i)
    (cut : ∀σ:K, Sign σ → sweepCount t Z e i σ r ≤ k) :
    (part s fun j=>residual x y Z e j ≤ r ∧ 1 ≤ rad (x j - x i)).length ≤ 2*(H*k) := by
  let side σ := fun j=>σ*(Z e).1 ≤ σ*cross x y i j ∧ σ*cross x y i j ≤ σ*(Z e).1+r
  have bound (σ : K) (sg : Sign σ) : (part s (side σ)).length ≤ H*k :=
    Nat.le_trans (top.clean i hi σ sg (σ*(Z e).1+r)) (Nat.mul_le_mul_left _ (cut _ sg))
  refine Nat.le_trans (Radar.count_union s (q:=side 1) (w:=side (-1)) ?_) ?_
  · intro j _ h
    obtain ⟨small,big⟩ := h
    have ne : x j-x i ≠ 0 := by intro v;rw [v] at big;unfold rad at big;grind
    have eq : residual x y Z e j = rad (cross x y i j - (Z e).1) * rad (x j-x i) := by
      rw [←mag_mul]
      unfold residual
      apply congrArg rad
      have b := top.shines _ top.mark _ hi
      have inv : (x j-x i)⁻¹*(x j-x i)=1 := by grind
      have := congrArg (fun z=>(y j-y i)*z) inv
      unfold cross Radar.val
      grind
    rw [eq] at small
    have l := OrderedRing.mul_le_mul_of_nonneg_left big
      (mag_nonneg (cross x y i j - (Z e).1))
    unfold side
    unfold rad at small l
    grind
  · rw [Nat.two_mul]
    exact Nat.add_le_add (bound _ (.inl rfl)) (bound _ (.inr rfl))

theorem pay (top : AtMark s t x y Z R H e)
    (cut : ∀i,attends e i → ∀σ:K, Sign σ → sweepCount t Z e i σ r ≤ k) :
    (shadow s x y Z e r).length ≤ 4*(H*k) := by
  let flag := fun i j=>residual x y Z e j ≤ r ∧ 1 ≤ rad (x j-x i)
  have a : attends e e.a := .inl rfl
  have d : attends e e.d := .inr (.inr (.inr rfl))
  refine Nat.le_trans (Radar.count_union s (q:=flag e.a) (w:=flag e.d) ?_) ?_
  · intro j _ h
    have l := top.gaps top.mark
    unfold flag rad
    grind
  · have u := pay_star top a (cut _ a)
    have v := pay_star top d (cut _ d)
    exact Nat.le_trans (Nat.add_le_add u v) (by omega)

theorem from_mark (thin : ThinLines s (point x y)) (top : AtMark s t x y Z (A:K) H e)
    (adj : AtMark s t x y Z (A:K) H f) (near : Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)))
    (pa : 0<A) (pn : 0<N) (fj : attends f j) :
    (shadow s x y Z e (2*((N:K)*residual x y Z e j))).length ≤ curtain A H N k := by
  have v : 0<(N:K) := by
    have := cast_le (K:=K) (show 1≤N by omega)
    grind
  have b : (N:K)*(N:K)⁻¹ = 1 := by grind
  have eq : rad (Radar.val Z f (x j) - Radar.val Z e (x j)) =
      ((N:K)*residual x y Z e j) * (N:K)⁻¹ := by
    rw [show (N:K)*residual x y Z e j = residual x y Z e j*(N:K) by grind,Semiring.mul_assoc,b,Semiring.mul_one]
    unfold residual
    rw [adj.shines _ adj.mark _ fj]
    rfl
  have p := OrderedRing.mul_nonneg (Std.le_of_lt v)
    (show 0≤residual x y Z e j from mag_nonneg _)
  obtain ⟨T,u,pt,pu,q,l,g⟩ := tighten pa pn p (Std.le_of_eq b.symm) eq
  obtain ⟨τ,st,c⟩ := narrow thin top adj near pt (incident_mem top.graph adj.mark fj) g
  apply pay top
  intro i m σ sg
  exact Nat.le_trans (top.double sg st m (by grind) pu q l) (Nat.mul_le_mul_left _ c)

def around (s : List V) (t : List (Quad V)) (x y : V → K) (Z : Quad V → K×K)
    (e : Quad V) (P : List (Quad V)) (k : Nat) :=
  part s (fun i => ∃f∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)) ∧ attends f i)

theorem buffer (thin : ThinLines s (point x y)) (top : AtMark s t x y Z (A:K) H e)
    (ok : ∀f∈P, AtMark s t x y Z (A:K) H f) (ep : e∈P)
    (pa : 0<A) (pn : 0<N) (k : Nat) :
    ∃r:K,0≤r ∧ (shadow s x y Z e (2*((N:K)*r))).length ≤ curtain A H N k ∧
      ∀f∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)) →
        ∀i, attends f i → residual x y Z e i ≤ r := by
  let W := around s t x y Z e P k
  have inh : e.a ∈ W := mem.mpr
    ⟨(top.graph.g.vertices _ top.mark).1,e,ep,Near.self _ _,.inl rfl⟩
  obtain ⟨j,hj,high⟩ :=
    Radar.high (List.ne_nil_of_mem inh) (residual x y Z e)
  obtain ⟨_,f,fp,c,g⟩ := mem.mp hj
  refine ⟨_,mag_nonneg _,from_mark thin top (ok _ fp) c pa pn g,?_⟩
  intro v vp near i vi
  exact high i (mem.mpr ⟨incident_mem top.graph (ok _ vp).mark vi,v,vp,near,vi⟩)

def meet (x y : V→K) (i j : V) : K × K :=
  (cross x y i j,y i - cross x y i j * x i)

def shell (A : Nat) := 4*A + 1

def budget (A H : Nat) := 5 + 4*(H*(price H (loops A (shell A))*5))

theorem meet_eq (x y : V→K) {i j : V} (gap : x i+1≤x j) :
    y i = (meet x y i j).1*x i + (meet x y i j).2 ∧
    y j = (meet x y i j).1*x j + (meet x y i j).2 := by
  have inv : (x j-x i)⁻¹*(x j-x i)=1 := by grind
  have := congrArg (fun q => (y j-y i)*q) inv
  simp only [meet,cross]
  grind

theorem shade (p : 1≤R) (q : 0≤r) (m h : K×K) (i j z : K)
    (gap : i+1≤j) (cx : Box R i) (cy : Box R z)
    (u : rad (h.1*i+h.2-(m.1*i+m.2))≤r)
    (v : rad (h.1*j+h.2-(m.1*j+m.2))≤r) :
    Box (2*((4*R+1)*r)) (h.1*z+h.2-(m.1*z+m.2)) := by
  have w : rad (h.1-m.1)*rad (j-i) ≤ 2*r := by
    rw [←mag_mul]; unfold rad at *;grind
  have d : 1≤rad (j-i) := by unfold rad;grind
  have := OrderedRing.mul_le_mul_of_nonneg_left d (mag_nonneg (h.1-m.1))
  have hh := Box.prod (show Box (2*r) (h.1-m.1) by unfold Box rad at *; grind)
    (show Box (2*R) (z-i) by unfold Box at *;grind)
  have s := OrderedRing.mul_nonneg (show 0≤R by grind) q
  unfold Box at *
  unfold rad at u
  grind

theorem save (k₁ : 0<k) (A H : Nat) :
    curtain A H (shell A) k ≤ budget A H*k := by
  unfold curtain budget
  have lt : k+4 ≤ 5*k := by omega
  have m := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H
    (Nat.mul_le_mul_left (price H (loops A (shell A))) lt))
  rw [Nat.add_mul]
  exact Nat.le_trans m (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_add_left _ _))

def address (s : List V) (t : List (Quad V)) (x y : V→K) (p : V × V) :=
  stamp s t x y (meet x y p.1 p.2)

theorem collar (thin : ThinLines s (point x y))
    (ok : ∀f∈P, AtMark s t x y Z (A:K) H f) (ep : e∈P)
    (pa : 0<A) (pk : 0<k) :
    ∃ W : List V, W.length ≤ budget A H*k ∧
      (∀f∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)) →
        ∀i, attends f i → i∈W) ∧
      ∀f∈P, ∀g∈P, Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)) →
        Near k (stamp s t x y (Z e)) (stamp s t x y (Z g)) →
        Near (budget A H*k) (stamp s t x y (Z e)) (address s t x y (f.a,g.b)) := by
  have top := ok e ep
  have a := top.size
  have eq : (shell A:K) = 4*(A:K)+1 := by
    unfold shell
    rw [Semiring.natCast_add,Semiring.natCast_mul];grind
  obtain ⟨r,pr,load,p⟩ := buffer thin top ok ep pa (show 0<shell A by unfold shell;omega) k
  rw [eq] at load
  have count := Nat.le_trans load (save pk _ _)
  refine ⟨_,count,?_,?_⟩
  · intro f m h i hi
    have u := OrderedRing.mul_nonneg (show 0≤(A:K) by grind) pr
    exact mem.mpr ⟨incident_mem top.graph (ok _ m).mark hi,Std.le_trans (p _ m h i hi) (show r≤2*((4*(A:K)+1)*r) by grind)⟩
  intro f mf g mg hf hg
  have l : attends f f.a := .inl rfl
  have r' : attends g g.b := .inr (.inl rfl)
  have gap : x f.a+1≤x g.b := (top.gap _ (ok _ mf).mark _ (ok _ mg).mark).1
  have y₀ := p f mf hf f.a l
  have y₁ := p g mg hg g.b r'
  have ax := top.box _ (incident_mem top.graph (ok _ mf).mark l)
  obtain ⟨u,v⟩ := meet_eq x y gap
  unfold residual at y₀ y₁
  rw [u] at y₀
  rw [v] at y₁
  apply rises _ _ _ count
  intro i hi side
  have b := shade a pr (Z e) (meet x y f.a g.b) (x f.a) (x g.b) (x i)
    gap ax (top.box _ hi) y₀ y₁
  change (y i < (Z e).1*x i+(Z e).2 ∧
      (meet x y f.a g.b).1*x i+(meet x y f.a g.b).2 ≤ y i) ∨
    (y i < (meet x y f.a g.b).1*x i+(meet x y f.a g.b).2 ∧
      (Z e).1*x i+(Z e).2 ≤ y i) at side
  unfold residual Radar.val rad
  unfold Box at b
  grind

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.collar
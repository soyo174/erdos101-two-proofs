import PaletteCollar101
import ApertureCollision101
/- DF §4a: two-sided star lower bounds at one good mark.
Budget uses a positive integer N, chosen before k or the radius. -/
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

def toll (A H N : Nat) := 4*H*price H (loops A N)

theorem pressured (top : AtMark s t x y Z (A:K) H e)
    (pa : 0<A) (pn : 0<N) (pr : 0≤r) (sg : Sign σ) :
    ∃T:K,0≤T ∧ 2*(A:K)*T ≤ r ∧ T≤r ∧
      (shadow s x y Z e (2*((N:K)*r))).length ≤
        toll A H N*sweepCount t Z e e.a σ T := by
  have v : 0<(N:K) := by
    have := cast_le (K:=K) (show 1≤N by omega)
    grind
  have b : (N:K)*(N:K)⁻¹ = 1 := by grind
  have eq : r = ((N:K)*r) * (N:K)⁻¹ := by
    rw [show (N:K)*r = r*(N:K) by grind,Semiring.mul_assoc,b,Semiring.mul_one]
  have p := OrderedRing.mul_nonneg (Std.le_of_lt v) pr
  obtain ⟨T,u,pt,pu,q,l,g⟩ := tighten pa pn p (Std.le_of_eq b.symm) eq
  have ap := top.size
  have tt : 2*(A:K)*T ≤ r ∧ T ≤ r := by
    have at₀ := OrderedRing.mul_le_mul_of_nonneg_right ap pt
    have at₁ := OrderedRing.mul_le_mul_of_nonneg_left at₀ (show 0≤(A:K) by grind)
    grind
  refine ⟨T,pt,tt.1,tt.2,?_⟩
  unfold toll
  rw [Nat.mul_assoc (4*H),Nat.mul_assoc 4]
  apply pay top
  intro i h τ st
  exact top.double st sg h (by grind) pu q l

theorem pressed_A (top : AtMark s t x y Z (A:K) H e)
    (pa : 0<A) (pn : 0<N) (pr : 0≤r) (sg : Sign σ) :
    (shadow s x y Z e (2*((N:K)*r))).length ≤
      toll A H N*sweepCount t Z e e.a σ r := by
  obtain ⟨T,_,_,m,b⟩ := pressured top pa pn pr sg
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (beam_mono top.graph.nd _ _ _ _ m))

theorem family (top : AtMark s t x y Z R H e) (g : Quad V) (m : g∈t) :
    (attends g e.a → e.a=g.a) ∧ (attends g e.d → e.d=g.d) := by
  have h := top.gaps m
  have s₀ := top.gap g m e top.mark
  have s₁ := top.gaps top.mark
  simp only [dots] at s₀
  unfold attends
  grind

theorem exchange (top : AtMark s t x y Z R H e) (sg : Sign σ) (r : K) :
    sweepCount t Z e e.a σ r ≤ H*sweepCount t Z e e.d (-σ) (2*R*r) := by
  have out (f : Quad V) (hf : f∈t) :
      x f.b≠x e.a ∧ Travel (-1*(x f.b-x e.a)) (x f.b-x e.d) (2*R) := by
    have b := top.gaps hf
    have h : x f.b+1≤x e.c := (top.gap _ hf _ top.mark).2.1
    have g := top.gaps top.mark
    have p := top.box _ (top.graph.g.vertices _ top.mark).1
    have q := top.box _ (top.graph.g.vertices _ hf).2.1
    have rp := top.size
    have := OrderedRing.mul_le_mul_of_nonneg_left (show x f.b-x e.d≤ -1 by grind)
      (show 0≤2*R by grind)
    unfold Travel Box at *; grind
  have m := top.relay (.inl rfl) (.inr (.inr (.inr rfl))) Quad.b (-1)
    (fun _ _=>.inr (.inl rfl)) out (σ:=σ) (by rw [show -1*σ = -σ by grind];exact sg.neg) r
  rw [show -1*σ = -σ by grind] at m
  exact m

theorem pressed_D (top : AtMark s t x y Z (A:K) H e)
    (pa : 0<A) (pn : 0<N) (pr : 0≤r) (sg : Sign σ) :
    (shadow s x y Z e (2*((N:K)*r))).length ≤
      toll A H N*H*sweepCount t Z e e.d σ r := by
  obtain ⟨T,_,m,_,b⟩ := pressured top pa pn pr sg.neg
  have l := exchange top sg.neg T
  rw [show - -σ = σ by grind] at l
  rw [Nat.mul_assoc (toll _ _ _)]
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans l
    (Nat.mul_le_mul_left _ (beam_mono top.graph.nd _ _ _ _ m))))

/-- Two rows on the same star differ in dual position and hence in
vertical residual at every point control by a bounded multiple. -/
theorem slide (top : AtMark s t x y Z R H e) (hi : attends e i)
    (m : f∈beam t Z e i 1 r) :
    f∈t ∧ attends f i ∧ Box r ((Z f).1-(Z e).1) ∧ Box (R*r) ((Z f).2-(Z e).2) := by
  obtain ⟨q,l,u⟩ := on_beam.mp m
  obtain ⟨ft,fi⟩ := mem.mp q
  have e₀ := top.shines _ top.mark _ hi
  have f₀ := top.shines _ ft _ fi
  have bx := top.box _ (incident_mem top.graph top.mark hi)
  have bs : Box r ((Z f).1 - (Z e).1) := by unfold Box; grind
  have g := Box.prod bx bs
  refine ⟨ft,fi,bs,?_⟩
  unfold Box at *
  grind

theorem offset_shadow (top : AtMark s t x y Z (A:K) H e) (hi : attends e i)
    (m : f∈beam t Z e i 1 r) (N : Nat) :
    (shadow s x y Z e (2*((N:K)*r))).length ≤
      (shadow s x y Z f (2*(((N+A:Nat):K)*r))).length := by
  obtain ⟨_,_,l,h⟩ := slide top hi m
  apply (cell top.graph.nv).length_le_of_subset
  intro j hj
  obtain ⟨js,q⟩ := mem.mp hj
  have w := Box.prod (top.box _ js) l
  refine mem.mpr ⟨js,?_⟩
  rw [Semiring.natCast_add]
  unfold residual Radar.val rad at q ⊢
  unfold Box at w h
  grind

theorem stacks_bound {M : Type} {B : List M} {F : M → List V} {s : List V} {k d : Nat}
    (nd : B.Nodup) (clean : ∀i∈B,(F i).Nodup)
    (sub : ∀i∈B, F i ⊆ s)
    (unique : ∀i∈B,∀j∈B,∀p,p∈F i → p∈F j → i=j)
    (big : ∀i∈B, k ≤ d*(F i).length) :
    B.length * k ≤ d*s.length := by
  have q : mass B (fun _=> k) ≤ mass B (fun i=>d*mass s (fun a=>tick (a∈F i))) := by
    apply mass_mono
    intro i m
    rw [Harvest.mtick]
    exact Nat.le_trans (big i m) (Nat.mul_le_mul_left _
      ((clean i m).length_le_of_subset (fun _ z=>mem.mpr ⟨sub i m z,z⟩)))
  have scale (L : List M) :
      mass L (fun i=>d*mass s (fun a=>tick (a∈F i))) =
      d*mass L (fun i=>mass s (fun a=>tick (a∈F i))) := by
    induction L with
    | nil => simp [CapAD101.mass_nil]
    | cons i l ih => rw [CapAD101.mass_cons,CapAD101.mass_cons,ih,Nat.mul_add]
  rw [mass_const,scale,Harvest.flip] at q
  have bound : mass s (fun a=>mass B (fun i=>tick (a∈F i))) ≤ mass s (fun _=>1) := by
    apply mass_mono
    intro a _
    rw [Harvest.mtick]
    by_cases p : ∃i∈B, a∈F i
    · obtain ⟨i,m,h⟩ := p
      refine Nat.le_trans ((cell nd).length_le_of_subset (l₂:=[i]) ?_) (by simp)
      intro j hj
      obtain ⟨r,d⟩ := mem.mp hj
      exact List.mem_singleton.mpr (unique _ r _ m _ d h)
    · refine Nat.le_trans ((cell nd).length_le_of_subset (l₂:=[]) ?_) (by simp)
      intro j hj
      exact (p ⟨j,mem.mp hj⟩).elim
  rw [mass_const,Nat.mul_one] at bound
  exact Nat.le_trans q (Nat.mul_le_mul_left _ bound)

def disk (t : List (Quad V)) (Z : Quad V → K×K) (e : Quad V) (w : K) :=
  part t (fun f=>Box w ((Z f).1-(Z e).1) ∧ Box w ((Z f).2-(Z e).2))

def toll2 (A H N : Nat) := toll A H N * H * toll A H (N+A)

theorem quadratic (top : AtMark s P x y Z (A:K) H e)
    (double : ∀f∈P, AtMark s t x y Z (A:K) H f)
    (pa : 0<A) (pn : 0<N) (pr : 0≤r) (many : k≤(shadow s x y Z e (2*((N:K)*r))).length) :
    k*k ≤ toll2 A H N*(disk t Z e (2*((A:K)*r))).length := by
  let B := beam P Z e e.d 1 r
  let F := fun f:Quad V=>beam t Z f f.a 1 r
  let W := disk t Z e (2*((A:K)*r))
  have a : ∀g:Quad V, attends g g.a := fun _=>.inl rfl
  have d : attends e e.d := .inr (.inr (.inr rfl))
  have bound : k≤toll A H N*H*B.length :=
    Nat.le_trans many (pressed_D top pa pn pr (.inl rfl))
  have sub (f) (m : f∈B) : F f ⊆ W := by
    obtain ⟨fh,_,b,c⟩ := slide top d m
    intro g mg
    obtain ⟨gt,_,u,v⟩ := slide (double _ fh) (a _) mg
    have := OrderedRing.mul_le_mul_of_nonneg_right top.size pr
    refine mem.mpr ⟨gt,?_⟩
    unfold Box at *
    grind
  have main : B.length * k ≤ toll A H (N+A) * W.length := by
    refine stacks_bound (F:=F) (cell (cell top.graph.nd)) ?_ sub ?_ ?_
    · intro f m
      exact cell (cell (double _ (slide top d m).1).graph.nd)
    · intro f fm g gm j jf jg
      obtain ⟨fp,fd,_⟩ := slide top d fm
      obtain ⟨gp,gd,_⟩ := slide top d gm
      have u := double _ fp
      have v := double _ gp
      obtain ⟨jt,j₀,_⟩ := slide u (a _) jf
      have j₁ := (slide v (a _) jg).2.1
      have eq : f.a=g.a := ((family u _ jt).1 j₀).trans ((family v _ jt).1 j₁).symm
      have gap := (top.gap f fp e top.mark).1
      have l := top.gaps top.mark
      simp only [dots] at gap
      have ne : e.d ≠ f.a := by grind
      exact two_labels top.graph top.shines top.gap fp gp fd gd (a f) (eq.symm ▸ a g) ne
    · intro f m
      exact Nat.le_trans many (Nat.le_trans (offset_shadow top d m N)
        (pressed_A (double _ (slide top d m).1) pa (by omega) pr (.inl rfl)))
  have bound₁ := Nat.mul_le_mul_right k bound
  rw [Nat.mul_assoc (toll A H N*H)] at bound₁
  unfold toll2
  rw [Nat.mul_assoc (toll A H N*H)]
  exact Nat.le_trans bound₁ (Nat.mul_le_mul_left _ main)

theorem dense_disk (top : AtMark s P x y Z (A:K) H e)
    (double : ∀f∈P, AtMark s t x y Z (A:K) H f)
    (pa : 0<A) (pn : 0<N) {γ : K} (width : (A:K) ≤ γ*(N:K))
    (pr : 0≤r) (many : k≤(shadow s x y Z e r).length) :
    k*k ≤ toll2 A H N*(disk t Z e (γ*r)).length := by
  have v : 0<(N:K) := by
    have := cast_le (K:=K) (show 1≤N by omega)
    grind
  obtain ⟨u,pu,eq⟩ := scale_down r pr (show 0<2*(N:K) by grind)
  have decomp : 2*((N:K)*u)=r := by grind
  have span : 2*((A:K)*u) ≤ γ*r := by
    have := OrderedRing.mul_le_mul_of_nonneg_right width pu
    rw [←eq]
    grind
  refine Nat.le_trans (quadratic top double pa pn pu (by rwa [decomp])) ?_
  apply Nat.mul_le_mul_left
  apply (cell (double _ top.mark).graph.nd).length_le_of_subset
  intro f h
  obtain ⟨ft,m,g⟩ := mem.mp h
  exact mem.mpr ⟨ft,m.widen span,g.widen span⟩

def inside (s : List V) (t : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) (H : Nat) := part t (good s t x y Z H)

theorem select (ar : Arena s t x y Z A H) :
    ∃L : List (Quad V), L.Sublist t ∧ H*(t.length-L.length) ≤ 4*(s.length*s.length) ∧
      ∀e∈L, ∀(N:Nat), 0<N → ∀γ:K, (A:K)≤γ*(N:K) → ∀r:K,0≤r → ∀k:Nat,
        k≤(shadow s x y Z e r).length → k*k ≤ toll2 A H N*(disk t Z e (γ*r)).length := by
  let P := inside s t x y Z H
  let L := inside s P x y Z H
  have sub : P.Sublist t := List.filter_sublist
  have sub' : L.Sublist P := List.filter_sublist
  have q : Arena s P x y Z A H := by
    refine ⟨?_,fun g m=>ar.shines g (sub.subset m),
      fun g m h u=>ar.gap _ (sub.subset m) _ (sub.subset u),ar.box,ar.size,ar.cost⟩
    exact ar.graph.restrict (List.Sublist.refl _) sub (fun _ h=>ar.graph.g.vertices _ (sub.subset h))
  refine ⟨L,sub'.trans sub,?_,?_⟩
  · have fee (B : List (Quad V)) (g : FrameGraph s B (point x y)) :
        H*B.length ≤ H*(inside s B x y Z H).length + 2*(s.length*s.length) := by
      have z := deleted g Z H
      have y := balance B (good s B x y Z H)
      rw [Nat.mul_left_comm] at z
      have b := congrArg (fun j=>H*j) y
      simp only [Nat.mul_add] at b
      unfold inside
      omega
    have a : H*t.length ≤ H*P.length + 2*(s.length*s.length) := fee t ar.graph
    have b : H*P.length ≤ H*L.length + 2*(s.length*s.length) := fee P q.graph
    rw [Nat.mul_sub]
    omega
  intro e m N hn γ g r hr k hk
  have top := q.top (mem.mp m).1 (mem.mp m).2
  exact dense_disk top (fun f h=>ar.top (mem.mp h).1 (mem.mp h).2)
    ar.size hn g hr hk

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.dense_disk
#print axioms Aperture101.Burst.Meter.select
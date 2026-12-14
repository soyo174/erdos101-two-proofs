import WaveScale101
namespace Array101.Wave
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)

theorem span_hi (p:0≤R) : 1≤span R:=by
  have a:1≤arm R:=by unfold arm tall;grind
  have:=OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤arm R by grind)
  unfold span;grind

theorem roof_hi (p:0≤R) : 2≤roof R:=by
  have a:=span_hi p
  have:=OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤span R by grind)
  unfold roof;grind

theorem chain {a b c:K} (g:0≤R) (v:a≤arm R*b) (w:b≤arm R*c): a≤span R*c:=by
  have p:0≤arm R:=by unfold arm tall;grind
  have:=OrderedRing.mul_le_mul_of_nonneg_left w p
  unfold span;grind

theorem ratio {a b:K} (g:0≤R) (bp:0<b) (l:a≤span R*b) (r:b≤span R*a) :
    2≤2*span R*b⁻¹*a ∧ 2*span R*b⁻¹*a≤roof R:=by
  have w:=span_hi g
  have b':=pos_inv bp
  have h:=Field.inv_mul_cancel (show b≠0 by grind)
  have low:=OrderedRing.mul_le_mul_of_nonneg_left r (show 0≤b⁻¹ by grind)
  have up:=OrderedRing.mul_le_mul_of_nonneg_left l (show 0≤b⁻¹ by grind)
  rw [h] at low
  rw [show b⁻¹*(span R*b)=span R by grind] at up
  have y:=OrderedRing.mul_le_mul_of_nonneg_left up (show 0≤span R by grind)
  unfold roof
  grind

theorem loc (o:Role):∃k:Nat,spinRole k .D=o:=by
  cases o
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨0,rfl⟩

theorem Beam.pivot (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (g:0≤R) (sz:s.length^2≤d*t.length) (pos:0<s.length):
    ∃L:List (Quad V),L.Sublist t ∧ s.length^2≤(2*d)*(2*d)*L.length ∧
      ∃h:K,0<h ∧ ∀e∈L,2≤h*rad (S e) ∧ h*rad (S e)≤roof R:=by
  obtain ⟨k,rfl⟩:=loc o
  rw [Nat.pow_two] at sz ⊢
  obtain ⟨L,st,b,e,he,y⟩:=Foil.seat (Rill.tips r.gr k) sz pos
  have h:=u _ he
  have j:=mag_nonneg (z (name (spinRole k .D) e))
  have :=OrderedRing.mul_le_mul_of_nonneg_right c j
  have a:0<rad (S e):=by grind
  refine ⟨L,st,b,2*span R*(rad (S e))⁻¹,OrderedRing.mul_pos
    (show 0<2*span R from by have:=span_hi g;grind) (pos_inv a),?_⟩
  intro f hf
  obtain ⟨m,hm,p,q⟩:=y f hf
  have j:=st.subset hf
  have ad:=spin_ne k (show Role.A≠.D by simp)
  have bd:=spin_ne k (show Role.B≠.D by simp)
  exact ratio g a
    (chain g (u.relay r l c j hm bd q.symm) (u.relay r l c hm he ad p))
    (chain g (u.relay r l c he hm ad p.symm) (u.relay r l c hm j bd q))

def price (d:Nat):=2*((2*d)*(2*d))

theorem Beam.latch (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (g:0≤R) (sz:s.length^2≤d*t.length) (pos:0<s.length):
    ∃L:List (Quad V),L.Sublist t ∧ s.length^2≤price d*L.length ∧
      ∃h:K,∀e∈L,2≤h*S e ∧ h*S e≤roof R:=by
  obtain ⟨L,sL,b,h,hp,y⟩:=u.pivot r l c g sz pos
  obtain ⟨F,a,m,hr⟩:=Foil.hit (P:=fun e=>0≤S e) (R:=fun e=>S e<0)
    b (fun _ _=>by grind)
  refine ⟨F,a.trans sL,m,?_⟩
  rcases hr with hr|hr
  · refine ⟨h,?_⟩
    intro e he
    have j:=y e (a.subset he)
    have:=hr _ he
    unfold rad at j
    grind
  · refine ⟨-h,?_⟩
    intro e he
    have j:=y e (a.subset he)
    have:=hr _ he
    rw [show -h*S e=h*rad (S e) by unfold rad;grind]
    exact j

end
end Array101.Wave

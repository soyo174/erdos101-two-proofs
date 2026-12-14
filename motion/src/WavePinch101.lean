import WaveDeploy101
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

theorem resize {c b:Nat} (dn:c*N≤n) (sz:n^2≤c*b)
    (ub:b≤m^2) (cp:0<c) (np:0<N) : N≤m:=by
  apply Nat.le_of_not_gt
  intro hn
  have x:n^2≤c*(m*m):=Nat.le_trans sz (Nat.mul_le_mul_left _ (by rw [←Nat.pow_two];exact ub))
  have a:=Nat.mul_le_mul dn dn
  rw [Nat.pow_two] at x
  have y:=Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hn) hn np) cp
  have :=Nat.le_mul_of_pos_left (c*(N*N)) cp
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at this
  grind

theorem pin (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (o:Role) (hR:0≤R) (hd:0<d) :
    ∃m:Nat,0<m ∧ ∃C:K,2≤C ∧ ∀{s:List V} {t:List (Quad V)}
      {x y z:V→K} {w:Quad V→K×K} {S T:Quad V→K},
      m≤s.length→s.length^2≤d*t.length→Raw s t x y w R→Lift t x z S T→
      Beam t z S o C→False:=by
  obtain ⟨B,hB⟩:=Sundial.arch cp (cap R)
  let I:=price d*Net.fee B
  have ip:0<I:=by unfold I price Net.fee;repeat' first |apply Nat.mul_pos|omega
  obtain ⟨m,mp,ε,ep,block⟩:=avoid_one law cg bar cp (B:K) I o
  obtain ⟨ρ,rp,eq⟩:=scale_down (w:=(2:K)) (by grind) ep
  let C:=2+roof R*ρ⁻¹
  have lo:2≤C:=by
    have a:=roof_hi hR
    have:=OrderedRing.mul_pos (show 0<roof R by grind) (pos_inv rp)
    unfold C;grind
  have m₀:roof R≤C*ρ:=by
    unfold C
    rw [Semiring.right_distrib,Semiring.mul_assoc,
      Field.inv_mul_cancel (show ρ≠0 by grind)]
    grind
  obtain ⟨u,up,uk⟩:=scale_down (w:=R+1) (by grind) rp
  let J:=if u≤1 then u else 1
  have jp:0<J:=by unfold J;grind
  refine ⟨I*m,Nat.mul_pos ip mp,C,lo,?_⟩
  intro s t x y z w S T N size raw lift beam
  obtain ⟨L,sub,rich,h,h₀⟩:=beam.latch raw lift lo hR size
    (Nat.lt_of_lt_of_le (Nat.mul_pos ip mp) N)
  let z' := fun i=>h*z i
  obtain ⟨a,ap,ab,sf⟩:=pick_small s x y z' jp
  have aq:a≤1:=by unfold J at ab;grind
  have asmall:a*R≤ρ:=by
    have:=OrderedRing.mul_le_mul_of_nonneg_right (show a≤u by unfold J at ab;grind) hR
    grind
  have hq:=fun e he=>(beam.restrict sub).narrow (raw.restrict sub) (lift.restrict sub)
    lo hR m₀ h₀ ap aq asmall (e:=e) he
  obtain ⟨p,ps,F,f,sz,W,r⟩:=enter (N:=B) (raw.restrict sub) sf
    ((lift.restrict sub).slide h a)
    (fun e he=>by have:=h₀ _ he;grind)
    (fun e he i=>by have:=(hq e he).2 i;unfold Box at *;unfold z';grind)
  have u₁:s.length^2≤I*F.length:=by
    unfold I;rw [Nat.mul_assoc]
    exact Nat.le_trans rich (Nat.mul_le_mul_left _ sz)
  have u₂:m≤p.length:=resize N u₁ (sides r.gr).2.2 ip mp
  have hg:=block u₂ r 0
  have line:F.length≤count F (fun e=>Box ε (slide x z' a (name o e)-0)):=by
    refine r.gr.nd.length_le_of_subset ?_
    intro e he
    refine Abel.selected.mpr ⟨he,?_⟩
    have u:=(hq e (f.subset he)).1
    change Box (ρ+ρ) (slide x z' a (name o e)) at u
    unfold Box at u ⊢
    grind
  have h:=Nat.le_trans (Nat.pow_le_pow_left ps.length_le 2) u₁
  exact Nat.not_lt_of_ge (Nat.le_trans h (Nat.mul_le_mul_left I line)) hg

/-- Even an auxiliary scalar collinear realization is not allowed
to have one label vanish relative to the slope of its mark. -/
theorem sharpen (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (o:Role) (hR:0≤R) (hd:0<d) :
    ∃m:Nat,0<m ∧ ∃C:K,2≤C ∧ ∀{s:List V} {t:List (Quad V)}
      {x y z:V→K} {w:Quad V→K×K} {S T:Quad V→K},
      m≤s.length→Raw s t x y w R→Lift t x z S T→
      d*count t (fun e=>C*rad (z (name o e))<rad (S e)) < s.length^2:=by
  obtain ⟨m,h,C,hc,r⟩:=pin law cg bar cp R d o hR hd
  refine ⟨m,h,C,hc,?_⟩
  intro s t x y z w S T big raw l
  let U:=Hol.select t (fun e=>C*rad (z (name o e))<rad (S e))
  have sub:U.Sublist t:=List.filter_sublist
  exact Nat.lt_of_not_ge (fun u=>r big u (raw.restrict sub) (l.restrict sub)
    (fun _ he=>(select_in he).2))

end
end Array101.Wave
#print axioms Array101.Wave.sharpen

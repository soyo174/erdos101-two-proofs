import ApertureReflect101
/- A pair of candidate bands, one on a definite side of the difference root. -/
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


def Facing (t : List (Quad V)) (x : V→K) (a b T : K) :=
  ∃ (J : Quad V→V) (τ : K), (J=Quad.b ∨ J=Quad.d) ∧ Sign τ ∧
    ∀g∈t, T≤τ*(a*x (J g)+b)

theorem steep (top : AtMark s t x y Z R H e) (p : 0≤T) (slope : 2*T≤a) (b : K) :
    Facing t x a b T := by
  by_cases all : ∀g∈t, a*x g.b+b ≤ -T
  · exact ⟨Quad.b,-1,.inl rfl,.inr rfl,fun g hg=>by have := all _ hg; grind⟩
  · have w : ∃ g∈t, -T<a*x g.b+b := by
      apply Classical.byContradiction; intro h
      exact all (fun g hg=>by grind)
    obtain ⟨g,gt,q⟩ := w
    refine ⟨Quad.d,1,.inr rfl,.inl rfl,?_⟩
    intro f ft
    have r : x g.b+1≤x f.c := (top.gap _ gt _ ft).2.1
    have r' : x f.c+1≤x f.d := (top.gap _ ft _ ft).2.2
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤x f.d-x g.b by grind)
      (show 0≤a by grind)
    grind

theorem facing (top : AtMark s t x y Z R H e) (p : 0≤T)
    (w : Box R r) (dist : 16*R*R*T≤rad (a*r+b)) :
    Facing t x a b (2*R*T) := by
  have q := top.size
  have p' : 0≤2*R*T := OrderedRing.mul_nonneg (by grind) p
  by_cases slope : 2*(2*R*T)≤a
  · exact steep top p' slope _
  by_cases down : 2*(2*R*T)≤-a
  · obtain ⟨J,τ,g,sg,v⟩ := steep top p' down (-b)
    exact ⟨J,-τ,g,sg.neg,fun f hf=>by have := v _ hf; grind⟩
  have spread (f : Quad V) (ft : f∈t) :
      Box (8*R*R*T) (a*(x f.b-r)) := by
    have bb := top.box _ (top.graph.g.vertices _ ft).2.1
    have c := Box.prod (show Box (4*R*T) a by unfold Box; grind)
      (show Box (2*R) (x f.b-r) by unfold Box at *; grind)
    rw [show 8*R*R*T=4*R*T*(2*R) by grind]
    exact c
  have ric := OrderedRing.mul_le_mul_of_nonneg_right q p'
  rcases (rad_far _ _).mp dist with up|dn
  · exact ⟨Quad.b,1,.inl rfl,.inl rfl,fun g hg=>by
          have c := (spread g hg).1
          grind⟩
  · exact ⟨Quad.b,-1,.inl rfl,.inr rfl,fun g hg=>by
          have c := (spread g hg).2
          grind⟩


theorem AtMark.sparse (top : AtMark s t x y Z R H e) (p : 0≤T) (js : j∈s)
    (far : 16*R*R*T≤rad (Radar.val Z f (x j)-Radar.val Z e (x j))) :
    ∃ τ, Sign τ ∧ sweepCount t Z e e.a τ T ≤ Radar.dist s x y Z e f := by
  have eq (w : K) : Radar.val Z f w-Radar.val Z e w =
      ((Z f).1-(Z e).1)*w+((Z f).2-(Z e).2) := by unfold Radar.val;grind
  rw [eq] at far
  obtain ⟨J,τ,alt,sg,bd⟩ := facing top p (top.box j js) far
  have via (g : Quad V) (gt : g∈t) : attends g (J g) ∧ x e.a+1≤x (J g) := by
    rcases alt with rfl|rfl
    · exact ⟨.inr (.inl rfl),(top.gaps gt).1⟩
    · exact ⟨.inr (.inr (.inr rfl)),(top.gaps gt).2.2.2.2.2⟩
  refine ⟨τ,sg,?_⟩
  refine fit (f:=J) (cell (cell top.graph.nd)) ?_ ?_
  · intro g hg
    obtain ⟨q,p,w⟩ := on_beam.mp hg
    obtain ⟨gt,ga⟩ := mem.mp q
    obtain ⟨jv,ja⟩ := via _ gt
    have js' := incident_mem top.graph gt jv
    have ax := top.box _ (top.graph.g.vertices _ top.mark).1
    have jx := top.box _ js'
    have t0 : 0≤x (J g)-x e.a := by grind
    have t1 : x (J g)-x e.a≤2*R := by unfold Box at *; grind
    have lo : 0≤τ*(Z g).1-τ*(Z e).1 := by grind
    have low := OrderedRing.mul_nonneg t0 lo
    have high := le_mul t1 (show τ*(Z g).1-τ*(Z e).1≤T by grind) t0 lo
    have sign := bd _ gt
    have g0 := top.shines _ gt _ ga
    have e0 := top.shines e top.mark e.a (.inl rfl)
    have g1 := top.shines _ gt _ jv
    have id : τ*(y (J g)-Radar.val Z e (x (J g))) =
        (x (J g)-x e.a)*(τ*(Z g).1-τ*(Z e).1) := by
      unfold Radar.val
      have := congrArg (fun t=>τ*t) (g0.symm.trans e0)
      have := congrArg (fun t=>τ*t) g1
      grind
    rw [←id] at low high
    refine mem.mpr ⟨js',?_⟩
    unfold Radar.meets
    rw [←eq] at sign
    rcases sg with rfl|rfl
    · left; constructor <;> grind
    · right; constructor <;> grind
  · intro g hg k hk id
    obtain ⟨gt,ga⟩ := mem.mp (on_beam.mp hg).1
    obtain ⟨kt,ka⟩ := mem.mp (on_beam.mp hk).1
    have m := via _ gt
    have ne : e.a≠J g := by grind
    exact two_labels top.graph top.shines top.gap gt kt ga ka m.1
      (by rw [id]; exact (via _ kt).1) ne

end
end Aperture101.Burst

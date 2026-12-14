import PaletteLedger101
import ApertureReach101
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

def lands (t : List (Quad V)) (J : Quad V → V) (i : V) := ∃g∈t,J g=i

def below (t : List (Quad V)) (J : Quad V → V) (x y : V→K) (p : K×K) (i : V) :=
  lands t J i ∧ y i < p.1*x i+p.2

def depth (s : List V) (t : List (Quad V)) (J : Quad V → V)
    (x y : V→K) (p : K×K) := (part s (below t J x y p)).length

def stamp (s : List V) (t : List (Quad V)) (x y : V→K) (p : K×K) : Point :=
  (depth s t Quad.b x y p,depth s t Quad.d x y p)

def pass (t : List (Quad V)) (J : Quad V → V) (x y : V→K)
    (Z : Quad V → K×K) (e f : Quad V) (i : V) :=
  lands t J i ∧ Radar.meets x y Z e f i

theorem directed (thin : ThinLines s (point x y)) (top : AtMark s t x y Z R H e)
    (ft : f∈t) (face : ∀g∈t, Radar.val Z e (x (J g)) ≤ Radar.val Z f (x (J g)))
    (le : depth s t J x y (Z f) ≤ depth s t J x y (Z e) + k) :
    (part s (pass t J x y Z e f)).length ≤ k+4 := by
  suffices u : (part s (pass t J x y Z e f)).length + depth s t J x y (Z e) ≤
      depth s t J x y (Z f)+CapAD101.pop s (fun i=>y i=Radar.val Z f (x i)) by
    have := Radar.closed top.graph thin top.shines top.gap ft
    omega
  unfold depth CapAD101.pop
  rw [← Harvest.mtick,← Harvest.mtick,← Harvest.mtick,← Harvest.msum,← Harvest.msum]
  apply mass_mono
  intro i _
  have h : lands t J i → Radar.val Z e (x i) ≤ Radar.val Z f (x i) := by
    rintro ⟨g,hg,rfl⟩
    exact face g hg
  unfold tick pass Radar.meets below
  unfold Radar.val at h ⊢
  grind

theorem narrow (thin : ThinLines s (point x y)) (top : AtMark s t x y Z R H e)
    (adj : AtMark s t x y Z R H f) (near : Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)))
    (p : 0≤T) (js : j∈s)
    (far : 16*R*R*T≤rad (Radar.val Z f (x j)-Radar.val Z e (x j))) :
    ∃ τ, Sign τ ∧ sweepCount t Z e e.a τ T ≤ k+4 := by
  have eq (w : K) : Radar.val Z f w-Radar.val Z e w =
      ((Z f).1-(Z e).1)*w+((Z f).2-(Z e).2) := by unfold Radar.val;grind
  rw [eq] at far
  obtain ⟨J,τ,alt,sg,bd⟩ := facing top p (top.box j js) far
  have d : Close k (depth s t J x y (Z e)) (depth s t J x y (Z f)) := by
    rcases alt with rfl|rfl
    · exact near.1
    · exact near.2
  have count : (part s (pass t J x y Z e f)).length ≤ k+4 := by
    have a := OrderedRing.mul_nonneg (show 0≤2*R by have := top.size;grind) p
    rcases sg with rfl|rfl
    · exact directed thin top adj.mark (fun g m=>by have h := bd _ m;rw [←eq] at h; grind) d.2
    · have z : pass t J x y Z e f = pass t J x y Z f e := by
        funext i;apply propext;unfold pass Radar.meets;rw [or_comm]
      rw [z]
      exact directed thin adj top.mark (fun g m=>by have h := bd _ m;rw [←eq] at h;grind) d.1
  have via (g : Quad V) (gt : g∈t) : attends g (J g) ∧ x e.a+1≤x (J g) := by
    rcases alt with rfl|rfl
    · exact ⟨.inr (.inl rfl),(top.gaps gt).1⟩
    · exact ⟨.inr (.inr (.inr rfl)),(top.gaps gt).2.2.2.2.2⟩
  refine ⟨τ,sg,?_⟩
  refine Nat.le_trans ?_ count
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
    refine mem.mpr ⟨js',⟨g,gt,rfl⟩,?_⟩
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

theorem rises (left right : K × K) (u : V → Prop)
    (lim : (part s u).length ≤ k) (p : ∀i∈s,
        (y i < left.1*x i+left.2 ∧ right.1*x i+right.2 ≤ y i) ∨
        (y i < right.1*x i+right.2 ∧ left.1*x i+left.2 ≤ y i) → u i) :
    Near k (stamp s t x y left) (stamp s t x y right) := by
  have h (J : Quad V → V) : Close k (depth s t J x y left) (depth s t J x y right) := by
    refine ⟨Nat.le_trans (Radar.count_union s (q:=below t J x y right) (w:=u) ?_)
      (Nat.add_le_add_left lim _),Nat.le_trans
        (Radar.count_union s (q:=below t J x y left) (w:=u) ?_) (Nat.add_le_add_left lim _)⟩
    all_goals
      intro i m e
      have h := p i m
      unfold below at *
      grind
  exact ⟨h _,h _⟩

theorem rows (z : Radar.dist s x y Z e f≤k) :
    Near k (stamp s t x y (Z e)) (stamp s t x y (Z f)) := by
  refine rises _ _ (Radar.meets x y Z e f) z ?_
  intro i _ h
  unfold Radar.meets Radar.val
  grind

theorem turn (i : V) (z : Radar.dist s x y Z e f≤k) :
    Close k (Radar.slot s x y Z i e) (Radar.slot s x y Z i f) := by
  refine ⟨Nat.le_trans (Radar.count_union s (q:=Radar.before x y Z i f)
    (w:=Radar.meets x y Z e f) ?_) (Nat.add_le_add_left z _),Nat.le_trans
      (Radar.count_union s (q:=Radar.before x y Z i e) (w:=Radar.meets x y Z e f) ?_)
        (Nat.add_le_add_left z _)⟩
  all_goals
    intro j _ h
    unfold Radar.before Radar.meets at *
    grind

theorem pace (thin : ThinLines s (point x y)) (top : AtMark s t x y Z R H e)
    (ft : f∈t) (ei : attends e i) (fi : attends f i)
    (ne : Close k (Radar.slot s x y Z i e) (Radar.slot s x y Z i f)) :
    Near (k+4) (stamp s t x y (Z e)) (stamp s t x y (Z f)) := by
  apply rows
  unfold Close at ne
  rcases Std.le_total (a:=(Z e).1) (b:=(Z f).1) with le|ge
  · have := Radar.slot_near top.graph thin top.shines top.gap top.mark ft ei fi le
    omega
  · rw [Radar.flip]
    have := Radar.slot_near top.graph thin top.shines top.gap ft top.mark fi ei ge
    omega

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.narrow
#print axioms Aperture101.Burst.Meter.pace
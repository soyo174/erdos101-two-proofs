import ApertureNormalize101
import AperturePrune101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {s F : List V} {u : V → List E} {L : Nat} {a : V → E → K×K}
  {w : E → K} {v v' : V → K×K} {r : List (V → K×K)}

def System (s F : List V) (u : V → List E) (a : V → E → K×K)
    (w : E → K) (r : List (V → K×K)) :=
  r.Nodup ∧ (∀ z ∈ r, Motion s u a z ∧ Fix F z) ∧
  ∀ p ∈ r, ∀ q ∈ r, inner s u a w p q = if q=p then 1 else 0

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem apart {r : List (V → K×K)} (h : System s F u a w r) (m : Motion s u a v) :
    ∃ z, Motion s u a z ∧ (∀ i ∈ F, z i=v i) ∧ ∀ p ∈ r, inner s u a w z p = 0 := by
  induction r with
  | nil => exact ⟨v,m,by simp,by simp⟩
  | cons p r ih =>
    obtain ⟨n,f,o⟩ := h
    obtain ⟨np,nr⟩ := List.nodup_cons.mp n
    have pr : System s F u a w r :=
      ⟨nr, fun z hz => f z (by simp [hz]), fun z hz q hq => o z (by simp [hz]) q (by simp [hq])⟩
    obtain ⟨z,mz,agree,op⟩ := ih pr
    have p0 : p ∈ p::r := by simp
    let c := -(inner s u a w z p)
    refine ⟨blend c z p,mz.blend (f p p0).1 c,?_,?_⟩
    · intro i hi
      unfold blend
      rw [(f p p0).2 i hi,agree i hi];apply Prod.ext <;> simp only <;> grind
    · intro b hb
      rw [inner_blend,o p p0 b hb]
      rw [List.mem_cons] at hb
      rcases hb with rfl | h'
      · unfold c;grind
      · rw [op b h',if_neg (show b ≠ p by rintro rfl;contradiction)];grind
end

theorem Mesh.adjoin (h : Mesh s u L a) (pl : 0<L) (cp : Supremum K) (p : Allowed w)
    {i : V} (hi : i ∈ s) (m : Motion s u a v) (f : Fix F v) (nz : v i ≠ (0,0))
    (o : System s (i::F) u a w r) :
    ∃ z, System s F u a w (z::r) := by
  obtain ⟨y,my,agree,perp⟩ := apart o m
  have ne : y i ≠ (0,0) := by rw [agree i (by simp)];exact nz
  obtain ⟨c,hc⟩ := rms cp (h.positive pl p hi ne)
  let z := Variation.scale c y
  have one : inner s u a w z z=1 := by
    unfold z
    rw [inner_scale,inner_flip,inner_scale,← Semiring.mul_assoc,hc]
  have zero (b) (hb : b ∈ r) : inner s u a w z b=0 := by
    unfold z; rw [inner_scale,perp _ hb];grind
  have nf : z ∉ r := fun hz => by have := zero z hz;grind
  refine ⟨z,List.nodup_cons.mpr ⟨nf,o.1⟩,?_,?_⟩
  · intro b hb
    rw [List.mem_cons] at hb
    rcases hb with rfl|hb
    · refine ⟨my.scale c,fun j hj => ?_⟩
      unfold z Variation.scale
      rw [agree j (by simp [hj]),f j hj]
      apply Prod.ext <;> simp only <;> grind
    · exact ⟨(o.2.1 b hb).1,fun j hj => (o.2.1 b hb).2 j (by simp [hj])⟩
  · intro b hb d hd
    rw [List.mem_cons] at hb hd
    rcases hb with rfl | hb
    · rcases hd with rfl | hd
      · rw [if_pos rfl];exact one
      · rw [zero _ hd,if_neg (by grind)]
    · rcases hd with rfl | hd
      · rw [inner_flip,zero _ hb,if_neg (by grind)]
      · exact o.2.2 _ hb _ hd

def Pins (s : List V) (u : V → List E) (a : V → E → K×K) (F : List V) :=
  ∀ v, Motion s u a v → Fix F v → Fix s v

theorem Mesh.many (h : Mesh s u L a) (pl : 0<L) (cp : Supremum K) (p : Allowed w)
    (m : Nat) (no : ∀ b : List V, b ⊆ s → b.length < m → ¬ Pins s u a b)
    (k : Nat) (sub : F ⊆ s) (small : F.length + k ≤ m) :
    ∃ r, System s F u a w r ∧ r.length=k := by
  induction k generalizing F with
  | zero => exact ⟨[],⟨by simp,by simp,by simp⟩,rfl⟩
  | succ k ih =>
    have bad := no F sub (by omega)
    have find : ∃ v, Motion s u a v ∧ Fix F v ∧ ∃ i ∈ s, v i ≠ (0,0) := by
      apply Classical.byContradiction
      intro fail
      exact bad fun v mv fv i hi => Classical.byContradiction (fun ne => fail ⟨v,mv,fv,i,hi,ne⟩)
    obtain ⟨v,mv,fv,i,hi,ne⟩ := find
    obtain ⟨r,o,hr⟩ := ih (F:=i::F) (by simp [List.cons_subset,hi,sub]) (by simp only [List.length_cons];omega)
    obtain ⟨z,b⟩ := h.adjoin pl cp p hi mv fv ne o
    exact ⟨z::r,b,by simp [hr]⟩

theorem Mesh.pins (h : Mesh s u L a) (pl : 0<L) (cp : Supremum K) {B : Nat}
    (hp : s.length ≤ 8*B*L) : ∃ F : List V, F ⊆ s ∧ F.length ≤ 4096*B ∧ Pins s u a F := by
  obtain ⟨w,p,k⟩ := h.kernel pl cp
  apply Classical.byContradiction
  intro no
  have fail (b : List V) (sub : b ⊆ s) (small : b.length < 4096*B+1) : ¬ Pins s u a b :=
    fun bpin => no ⟨b,sub,by omega,bpin⟩
  obtain ⟨r,o,mr⟩ := h.many pl cp p _ fail (4096*B+1) (F:=[]) (by simp) (by simp)
  have lim := k _ r id o.1 (fun _ j => (o.2.1 _ j).1) o.2.2
  have := main_ratio pl hp lim
  omega


open CapVal101 CapViewAD101
open CapAD101 (Quad)

/-- Exact finite no-five subgraph, with a coordinate frame controlling all
first-order motions. Membership in this frame fixes velocities pointwise.
No algebraicity, generic realization, or angular-separation premise. -/
theorem rigid_core {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {B : Nat} (cp : Supremum K) (p : 0 < B) (large : 4*B ≤ s.length)
    (big : s.length^2 ≤ B*t.length) (g : FrameGraph s t (point x y))
    (thin : ThinLines s (point x y)) (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) :
    ∃ r : List V, ∃ m : List (Quad V), ∃ F : List V, r.Sublist s ∧ m.Sublist t ∧
      FrameGraph r m (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines m x y Z ∧ Gap Net.dots m x ∧ s.length^2 ≤ 2*B*m.length ∧
      (∀ i ∈ r, 2*(s.length/(4*B)) ≤ (pencil m i).length) ∧
      F ⊆ r ∧ F.length ≤ 4096*B ∧ (∀ v, Tangent m x Z v → Fix F v → Fix r v) := by
  obtain ⟨r,m,hr,hm,k,d,f,gap,pos,fit,size,deg⟩ := cut p large big g thin sh sep
  obtain ⟨F,sub,lim,pin⟩ := (mesh_of k f gap deg).pins pos cp (Nat.le_trans hr.length_le fit)
  exact ⟨r,m,F,hr,hm,k,d,f,gap,size,deg,sub,lim,
    fun v hv => pin v (Tangent.motion k hv)⟩

end
end Aperture101.Variation

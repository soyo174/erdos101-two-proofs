import PalmLayers101
import PalmDiffuse101
/-! Push physical labels and marks down to their angular values. The map
from labels to values can be highly noninjective. -/
namespace Array101.Abel.Palette
open Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 900000
variable {V E W F : Type} {s : List V} {t : List E} {a b c : E → V}
  {A B C : F → W} {L D N : Nat}

def vals (s : List V) (x : V → W) := tidy (s.map x)

theorem val_in {w : W} {x : V → W} :
    w ∈ vals s x ↔ ∃ v ∈ s, x v = w :=
  mem_tidy.trans List.mem_map

theorem val_at {x : V → W} {v : V} (hv : v ∈ s) : x v ∈ vals s x :=
  val_in.mpr ⟨v,hv,rfl⟩

theorem size (s : List V) (x : V → W) : total (vals s x) (frequency s x) = s.length := by
  unfold frequency
  rw [flip _ _ (fun w v => x v = w)]
  have once (v : V) (hv : v ∈ s) : count (vals s x) (fun w => x v = w) = 1 := by
    let p := select (vals s x) (fun w => x v = w)
    have one : x v ∈ p := selected.mpr ⟨val_at hv,rfl⟩
    have many : p ⊆ [x v] := fun i hi => List.mem_singleton.mpr (select_in hi).2.symm
    have hd : p.Nodup := List.filter_sublist.nodup (clean _)
    exact Nat.le_antisymm (hd.length_le_of_subset many) (List.length_pos_of_mem one)
  rw [← Nat.mul_one s.length,← total_flat]
  apply Nat.le_antisymm <;> refine total_mono _ ?_ <;> intro v hv <;>
    rw [once v hv] <;> exact Nat.le_refl _

theorem Simple.transfer {x : V → W} {q : E → F} (h : Simple s t a b)
    (nd : t.Nodup) (ha : ∀ i ∈ t, x (a i) = A (q i))
    (hb : ∀ i ∈ t, x (b i) = B (q i)) (e : F) :
    frequency t q e ≤ frequency s x (A e) * frequency s x (B e) := by
  let T := select t (fun i => q i = e)
  let P := select s (fun v => x v = A e)
  let Q := select s (fun v => x v = B e)
  change T.length ≤ P.length*Q.length
  rw [← box_length]
  refine charge (f:=fun i => (a i,b i)) (List.filter_sublist.nodup nd) ?_ ?_
  · intro i hi
    obtain ⟨it,hq⟩ := select_in hi
    exact mem_box.mpr ⟨selected.mpr ⟨(h.1 _ it).1,(ha _ it).trans (congrArg A hq)⟩,
      selected.mpr ⟨(h.1 _ it).2,(hb _ it).trans (congrArg B hq)⟩⟩
  intro i hi j hj eq
  exact h.2 _ (select_in hi).1 _ (select_in hj).1 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem atom (x : V → W) (q : E → F)
    (ab : Simple s t a b) (bc : Simple s t b c) (ca : Simple s t c a)
    (nd : t.Nodup) (pos : 0 < t.length)
    (ha : ∀ i ∈ t, x (a i) = A (q i))
    (hb : ∀ i ∈ t, x (b i) = B (q i))
    (hc : ∀ i ∈ t, x (c i) = C (q i))
    (ab' : Simple (vals s x) (vals t q) A B) (bc' : Simple (vals s x) (vals t q) B C)
    (ca' : Simple (vals s x) (vals t q) C A)
    (sp : Sparse (vals s x) (vals t q) A B C (8*D) N)
    (dense : s.length*s.length ≤ D*t.length) (hd : 0 < D) :
    ∃ e ∈ t, t.length < 4*(N*N)*frequency t q (q e) := by
  have h := heavy (w:=frequency s x) (μ:=frequency t q) ab' bc' ca' (clean _)
    (by rw [size];exact pos) sp
    (fun e _ => ⟨ab.transfer nd ha hb e,bc.transfer nd hb hc e,ca.transfer nd hc ha e⟩)
    (by rw [size,size];exact dense) hd
  rw [size] at h
  obtain ⟨v,hv,cap⟩ := h
  obtain ⟨e,he,rfl⟩ := val_in.mp hv
  exact ⟨e,he,cap⟩


open Lean.Grind Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem separated (bar : Barrier V K) (cage : Cages V K) (cp : Supremum K)
    (D N : Nat) (hd : 0 < D) :
    ∃ J : Nat, 0 < J ∧ ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
      ∀ {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
        ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
        (∀ i ∈ s, Box R (x i)) →
        ∀ {W F : Type} (angle : V → W) (q : Quad V → F) (A B C : F → W),
          (∀ i ∈ t, angle i.a = A (q i)) → (∀ i ∈ t, angle i.b = B (q i)) →
          (∀ i ∈ t, angle i.c = C (q i)) →
          Simple (vals s angle) (vals t q) A B → Simple (vals s angle) (vals t q) B C →
          Simple (vals s angle) (vals t q) C A →
          Sparse (vals s angle) (vals t q) A B C (8*D) N →
          ∃ e ∈ t, ∃ f ∈ t, q e = q f ∧ ¬ Box ε (ratio dots x e - ratio dots x f) := by
  obtain ⟨J,hJ,ban⟩ := cage.diffuse bar cp D (4*(N*N)+1) hd (by omega)
  refine ⟨J,hJ,?_⟩
  intro R hR
  obtain ⟨ε,hε,cut⟩ := ban R hR
  refine ⟨ε,hε,?_⟩
  intro s t x y Z sz den gr thin sh gap bd W F angle q A B C ha hb hc ab' bc' ca' sp
  have ab : Simple s t Quad.a Quad.b :=
    ⟨fun i hi => ⟨(gr.g.vertices i hi).1,(gr.g.vertices i hi).2.1⟩,
      fun i hi j hj a b => gr.uq _ hi _ hj (i.a,i.b) (by simp [edges]) (by simp [edges,a,b])⟩
  have bc : Simple s t Quad.b Quad.c :=
    ⟨fun i hi => ⟨(gr.g.vertices i hi).2.1,(gr.g.vertices i hi).2.2.1⟩,
      fun i hi j hj b c => gr.uq _ hi _ hj (i.b,i.c) (by simp [edges]) (by simp [edges,b,c])⟩
  have ca : Simple s t Quad.c Quad.a :=
    ⟨fun i hi => ⟨(gr.g.vertices i hi).2.2.1,(gr.g.vertices i hi).1⟩,
      fun i hi j hj c a => gr.uq _ hi _ hj (i.a,i.c) (by simp [edges]) (by simp [edges,a,c])⟩
  have sn : 0 < s.length := Nat.lt_of_lt_of_le hJ sz
  have tn : 0 < t.length := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos sn sn) den)
  obtain ⟨f,hf,thick⟩ := atom angle q ab bc ca gr.nd tn ha hb hc ab' bc' ca' sp den hd
  apply Classical.byContradiction
  intro no
  have lim := cut sz den gr thin sh gap bd (ratio dots x f)
  have cover : frequency t q (q f) ≤ count t (fun e => Box ε (ratio dots x e - ratio dots x f)) :=
    count_mono _ fun e he eq => Classical.byContradiction fun ne => no ⟨_,he,_,hf,eq,ne⟩
  have up := Nat.le_trans (Nat.mul_le_mul_left (4*(N*N)+1) cover) lim
  rw [Nat.add_mul,Nat.one_mul] at up
  omega

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.atom
#print axioms Array101.Abel.Palette.separated

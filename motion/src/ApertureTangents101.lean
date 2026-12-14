import ApertureKernel101
import ApertureSequence101

/- Actual point motions on FrameGraph over any ordered field. -/
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open CapVal101 CapViewAD101 
open CapAD101 (Quad)
variable {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f : Quad V} {L : Nat}

def pencil (t : List (Quad V)) (i : V) := Net.part t fun e => attends e i

def weight (x : V → K) (i : V) (e : Quad V) :=
  if i=e.a then x e.c - x e.b
  else if i=e.b then x e.a - x e.d
  else if i=e.c then x e.d - x e.a
  else x e.b - x e.c

def normal (x : V → K) (Z : Quad V → K×K) (i : V) (e : Quad V) :=
  (-(Z e).1 * weight x i e, weight x i e)

/-- Every derivative preserving the indicated point-line incidences satisfies
these linear equations; the motion of the line itself may depend on the mark. -/
def Tangent (t : List (Quad V)) (x : V → K) (Z : Quad V → K×K) (v : V → K×K) :=
  ∀ e ∈ t, ∃ m b : K, ∀ i, attends e i → (v i).2 - (Z e).1*(v i).1 = m*x i+b

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem line_perm (g : FrameGraph s t (point x y)) (he : e ∈ t) :
    (ends s (pencil t) e).Perm [e.a,e.b,e.c,e.d] := by
  apply (List.perm_ext_iff_of_nodup (Net.cell g.nv) (g.g.properE e he)).mpr
  intro i
  have ri : attends e i → i ∈ s := incident_mem g he
  simp only [Net.mem,pencil,he,true_and,attends,List.mem_cons,List.not_mem_nil,
    or_false] at *
  exact ⟨fun h => h.2,fun h => ⟨ri h,h⟩⟩

theorem no_line (s : List V) (he : e ∉ t) : ends s (pencil t) e = [] := by
  by_cases h : ends s (pencil t) e = []
  · exact h
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
    exact (he (Net.mem.mp (Net.mem.mp hi).2).1).elim

theorem perm_tot {r : List V} (p : s.Perm r) (f : V → K) : tot s f = tot r f := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [tc,tc,h]
  | swap => simp only [tc];grind
  | trans _ _ h h' => rw [h,h']

theorem Tangent.motion (g : FrameGraph s t (point x y)) {v : V → K×K}
    (tan : Tangent t x Z v) : Motion s (pencil t) (normal x Z) v := by
  intro e
  by_cases he : e ∈ t
  · obtain ⟨m,b,h⟩ := tan e he
    have lin (i) (hi : attends e i) : dot (normal x Z i e) (v i) = weight x i e*(m*x i+b) := by
      rw [← h i hi];unfold dot normal;simp only;grind
    have nd := g.g.properE e he
    simp only [CapAD101.proper,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
      _root_.not_or,List.nodup_nil,and_true] at nd
    rw [perm_tot (line_perm g he)]
    simp only [tc,tn]
    rw [lin _ (show attends e e.a by simp [attends]),lin _ (show attends e e.b by simp [attends]),
      lin _ (show attends e e.c by simp [attends]),lin _ (show attends e e.d by simp [attends])]
    unfold weight
    grind
  · rw [no_line s he,tn]

theorem equal_gradient (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (he : e∈t) (hf : f∈t) (ei : attends e i) (fi : attends f i)
    (eq : (Z e).1 = (Z f).1) : e=f := by
  apply Classical.byContradiction
  intro neq
  obtain ⟨j,jh,far⟩ := g.apart e he f hf neq
  have ee := sh e he i ei
  have ff := sh f hf i fi
  have ie := sh e he j jh
  have fa := sh f hf f.a (show attends f f.a by simp [attends])
  have fb := sh f hf f.b (show attends f f.b by simp [attends])
  rw [coord_expr x y f.a f.b j] at far
  rw [eq] at ee ie
  grind
end

theorem order (sep : Gap Net.dots t x) (he : e ∈ t) :
    x e.a < x e.b ∧ x e.b < x e.c ∧ x e.c < x e.d := by
  have z := sep _ he _ he
  unfold Net.dots at z
  simp only at z;grind

theorem two_labels (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x)
    (he : e∈t) (hf : f∈t) (ei : attends e i) (fi : attends f i)
    (ej : attends e j) (fj : attends f j) (ne : i≠j) : e=f := by
  have o := order sep he
  have dif : x i ≠ x j := by unfold attends at ei ej;grind
  have ei' := sh e he i ei
  have fi' := sh f hf i fi
  have ej' := sh e he j ej
  have fj' := sh f hf j fj
  apply equal_gradient g sh he hf ei fi
  grind

theorem weight_ne (sep : Gap Net.dots t x) (he : e ∈ t) :
    weight x i e ≠ 0 := by
  have o := order sep he
  unfold weight;grind

theorem mesh_of (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (deep : ∀ i ∈ s, 2*L ≤ (pencil t i).length) :
    Mesh s (pencil t) L (normal x Z) := by
  refine ⟨g.nv,fun _ _ => Net.cell g.nd,?_,?_,deep,?_⟩
  · intro e
    by_cases he : e ∈ t
    · rw [(line_perm g he).length_eq];exact Std.le_refl 4
    · rw [no_line _ he];simp
  · intro i _ j _ ne e he f hf ie jf
    exact two_labels g sh sep (Net.mem.mp he).1 (Net.mem.mp hf).1
      (Net.mem.mp he).2 (Net.mem.mp hf).2 (Net.mem.mp ie).2 (Net.mem.mp jf).2 ne
  · intro i _ e he f hf ne
    obtain ⟨eh,ei⟩ := Net.mem.mp he
    obtain ⟨fh,fi⟩ := Net.mem.mp hf
    have ce := weight_ne (i:=i) sep eh
    have cf := weight_ne (i:=i) sep fh
    have neq : (Z e).1 ≠ (Z f).1 := fun a => ne (equal_gradient g sh eh fh ei fi a)
    unfold Variation.wedge normal
    simp only;grind

theorem tangent_kernel (cp : Supremum K) (g : FrameGraph s t (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (pl : 0<L)
    (deep : ∀ i ∈ s, 2*L ≤ (pencil t i).length) :
    ∃ w : Quad V → K, Allowed w ∧ ∀ (T : Type) (r : List T) (b : T → V → K×K),
      r.Nodup → (∀ j ∈ r, Tangent t x Z (b j)) →
      OnBasis s (pencil t) (normal x Z) w r b → (r.length : K) * (L:K) ≤ 512 * (s.length:K) := by
  obtain ⟨w,p,h⟩ := (mesh_of g sh sep deep).kernel pl cp
  exact ⟨w,p,fun T r b n m => h T r b n (fun j h => Tangent.motion g (m j h))⟩

end
end Aperture101.Variation

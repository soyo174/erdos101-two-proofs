import ApertureKernel101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]


theorem rms (cp : Supremum K) {x : K} (xp : 0 < x) :
    ∃ c : K, c*c*x = 1 := by
  let P := fun t => 0 < t ∧ t*t ≤ x
  have z : ∃ y, P y := by
    by_cases h : x ≤ 1
    · have k := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt xp)
      exact ⟨x,xp,by grind⟩
    · exact ⟨1,by grind,by grind⟩
  have bd : ∃ y, ∀ t, P t → t ≤ y := by
    refine ⟨1+x,?_⟩
    rintro t ⟨p,h⟩
    by_cases q : t ≤ 1
    · grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ t by grind) (Std.le_of_lt p)
      grind
  obtain ⟨r,ub,sup⟩ := cp P z bd
  obtain ⟨y,hy⟩ := z
  have h1 := ub y hy
  have p : 0 < r := Std.lt_of_lt_of_le hy.1 h1
  let t := x / r
  have k : t*r=x := div_ok p
  have tp : 0 < t := div_positive xp p
  let m := (r+t)/2
  have mp : 0 < m := div_positive (by grind) (by grind)
  have q : 2*m = r+t := by unfold m;grind
  have ge : x ≤ m*m := by
    have a := OrderedRing.sq_nonneg (a:=r-t)
    have e : (r-t)^2 = 4*(m*m-x) := by grind
    grind
  have small : r ≤ m := by
    apply sup
    rintro u ⟨up,b⟩
    apply drop_right mp
    by_cases hh : m < u
    · have := OrderedRing.mul_lt_mul_of_pos_left hh up
      grind
    · exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) (Std.le_of_lt mp)
  have g := ub (x/m) (by
    have pp := div_positive xp mp
    have jj := div_ok (x:=x) mp
    have lt : x/m ≤ m := drop_right mp (by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left lt (Std.le_of_lt pp)
    exact ⟨pp,by grind⟩)
  have q1 := OrderedRing.mul_le_mul_of_nonneg_right g (Std.le_of_lt mp)
  rw [div_ok mp] at q1
  have tg : t ≤ m := drop_right p (by grind)
  have eq : t=r := by grind
  refine ⟨1/r,?_⟩
  rw [← k,eq]
  have k' : (1/r)*r=1 := div_ok p
  grind

variable {s : List V} {u : V → List E} {L : Nat} {a : V → E → K×K}
  {w : E → K} {v v' : V → K×K} {t : List T}

def inner (s : List V) (u : V → List E) (a : V → E → K×K) (w : E → K)
    (v v' : V → K×K) :=
  tot (slots s u) (fun z => w z.2 * glimpse a v z * glimpse a v' z)

def Fix (s : List V) (v : V → K×K) := ∀ i ∈ s, v i = (0,0)
def blend (c : K) (v v' : V → K×K) := fun i =>
  ((v i).1+c*(v' i).1,(v i).2+c*(v' i).2)
def scale (c : K) (v : V → K×K) := fun i => (c*(v i).1,c*(v i).2)

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem inner_flip (v v' : V → K×K) :
    inner s u a w v v' = inner s u a w v' v := by
  apply same
  intros;grind

theorem inner_scale (c : K) (v v' : V → K×K) :
    inner s u a w (scale c v) v' = c*inner s u a w v v' := by
  unfold inner
  rw [←distribute]
  apply same
  intro i _
  unfold scale glimpse dot
  simp only;grind

theorem inner_blend (c : K) (v v' z : V → K×K) :
    inner s u a w (blend c v v') z = inner s u a w v z + c*inner s u a w v' z := by
  unfold inner
  rw [←distribute,←plus]
  apply same
  intro i _
  unfold blend glimpse dot
  simp only;grind

theorem Motion.scale (h : Motion s u a v) (c : K) :
    Motion s u a (scale c v) := by
  intro e
  rw [same (g:=fun i => c*dot (a i e) (v i)) (by
    intros;unfold Variation.scale dot;simp only;grind),distribute,h e];grind

theorem Motion.blend (h : Motion s u a v) (m : Motion s u a v') (c : K) :
    Motion s u a (blend c v v') := by
  intro e
  rw [same (g:=fun i => dot (a i e) (v i) + c*dot (a i e) (v' i)) (by
    intros;unfold Variation.blend dot;simp only;grind),plus,distribute,h e,m e];grind
end

theorem Mesh.positive (h : Mesh s u L a) (pl : 0<L) (p : Allowed w) {i}
    (hi : i ∈ s) (nz : v i ≠ (0,0)) : 0 < inner s u a w v v := by
  have size := h.degree i hi
  have sh := h.turn i hi
  have nd := h.rows i hi
  have find : ∃ e ∈ u i, dot (a i e) (v i) ≠ 0 := by
    cases el : u i with
    | nil => rw [el] at size;simp only [List.length_nil] at size;omega
    | cons e t =>
      cases t with
      | nil => rw [el] at size;simp only [List.length_nil,List.length_cons] at size;omega
      | cons f t =>
        have he : e ∈ u i := by simp [el]
        have hf : f ∈ u i := by simp [el]
        have ne : e ≠ f := by rw [el] at nd;simp at nd;grind
        have wedge := sh _ he _ hf ne
        by_cases z : dot (a i e) (v i) = 0
        · refine ⟨f,by simp,?_⟩
          intro eq
          unfold Variation.wedge at wedge
          unfold dot at z eq
          apply nz
          apply Prod.ext <;> simp only <;> grind
        · exact ⟨e,by simp,z⟩
  obtain ⟨e,he,ne⟩ := find
  let f := fun z : V×E => w z.2 * glimpse a v z * glimpse a v z
  have all (z : V×E) : 0 ≤ f z := by
    unfold f
    rw [Semiring.mul_assoc,← Semiring.pow_two]
    exact OrderedRing.mul_nonneg (Std.le_of_lt (p _).1) OrderedRing.sq_nonneg
  have good : 0 < f (i,e) := by
    unfold f
    rw [Semiring.mul_assoc,← Semiring.pow_two]
    exact OrderedRing.mul_pos (p _).1 (sq_pos ne)
  exact Std.lt_of_lt_of_le good (single (f:=f) (fun z _ => all z) (in_slots.mpr ⟨hi,he⟩))

end
end Aperture101.Variation

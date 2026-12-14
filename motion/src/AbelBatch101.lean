import AbelDebit101
namespace Array101.Abel.Chase
open Lean.Grind Classical Aperture101
open Lean.Grind.IntModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
open Array101.Abel.Monochrome
open Array101.Abel.Lattice (Vector Slot unit row eval eval_sub eval_add eval_scaled eval_zero eval_unit)
noncomputable section
set_option maxHeartbeats 1100000
variable {E V G : Type} [IntModule G] {s : List V} {t : List E} {r : Row V E}
  {a b c : V → G} {x y z : Vector V}
variable {i : Fin 3} {u v w : V} {m n : Nat} {L : Nat → Nat} {p : Nat → G → Prop}

open CapVal101 CapViewAD101 Aperture101.Burst
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {l : List (Quad V)} {x' y' : V → K} {Z : Quad V → K × K}

open Array101.Hol
variable {d k J M A : Nat}

/-- Many rows touch one fixed tag. No separation or transitivity assumption. -/
theorem batch (s : List V) (t : List E) (R : E → V → Prop)
    (size : 0 < s.length) (large : ∀ e ∈ t, s.length ≤ k*count s (R e)) :
    ∃ v ∈ s, t.length ≤ k*count t (fun e => R e v) := by
  obtain ⟨v,hv,hi⟩ := maximum (fun i => count t (fun e => R e i)) size
  refine ⟨v,hv,Nat.le_of_mul_le_mul_left ?_ size⟩
  rw [Nat.mul_comm s.length t.length,← total_flat]
  refine Nat.le_trans (total_mono t large) ?_
  rw [total_const]
  simp only [count_total]
  rw [total_flip t s (fun e i => yes (R e i)),Nat.mul_left_comm]
  simp only [count_total] at hi
  exact Nat.mul_le_mul_left _ (total_le _ _ _ hi)

def rod (i : Fin 3) (e : Quad V) := if i = 0 then e.a else if i = 1 then e.b else e.c

def Hits (l : List (Quad V)) (L : Nat → Nat) (M : Nat) (i : Fin 3) (e : Quad V) (v : V) :=
  Near l dots L i (rod i e) v M

def trail (s : List V) (t l : List (Quad V)) (L : Nat → Nat) (M : Nat) (i : Fin 3) :=
  (used s t (rod i)).flatMap fun v =>
    (select s (fun u => Near l dots L i v u M)).map (Prod.mk v)

theorem inTrail {F : List (Quad V)} {e : Quad V} (he : e ∈ F)
    (hv : rod i e ∈ s) (hu : u ∈ s) (h : Hits l L M i e u) :
    (rod i e,u) ∈ trail s F l L M i :=
  List.mem_flatMap.mpr ⟨_,Net.mem.mpr ⟨hv,e,he,rfl⟩,List.mem_map.mpr
    ⟨_,selected.mpr ⟨hu,h⟩,rfl⟩⟩

theorem trailCap {F : List (Quad V)}
    (small : ∀ e ∈ F, count s (Hits l L M i e) ≤ k) :
    (trail s F l L M i).length ≤ s.length*k := by
  have sub : (used s F (rod i)).Sublist s := List.filter_sublist
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right k sub.length_le)
  simp only [trail,List.length_flatMap,List.length_map]
  apply total_le
  intro v hv
  obtain ⟨_,e,he,rfl⟩ := Net.mem.mp hv
  exact small _ he

def farSet (s : List V) (t l : List (Quad V)) (L : Nat → Nat) (M : Nat) :=
  trail s t l L M 0 ++ trail s t l L M 1 ++ trail s t l L M 2

theorem farEnough {F : List (Quad V)} (sl : F.Sublist l) (gr : Ground dots s F) :
    Watched F L M (farSet s F l L M) := by
  intro e he f hf a b c
  obtain ⟨u,v,w,_⟩ := gr e he
  obtain ⟨x,y,z,_⟩ := gr f hf
  exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (inTrail (i:=0) he u x (Near.lift a sl.subset))))),
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (inTrail (i:=1) he v y (Near.lift b sl.subset))))),
    List.mem_append.mpr (.inr (inTrail (i:=2) he w z (Near.lift c sl.subset)))⟩

def high (s : List V) (l : List (Quad V)) (L : Nat → Nat) (M J : Nat) (i : Fin 3)
    (e : Quad V) := s.length < 3*J*count s (Hits l L M i e)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem crowded (claim : Chargeable V K (2*d) A J M L) (pos : 0<J)
    (size : J ≤ s.length) (den : s.length*s.length ≤ d*l.length)
    (fr : FrameGraph s l (point x' y')) (thin : ThinLines s (point x' y'))
    (sh : Shines l x' y' Z) (gap : Gap dots l x') (bx : ∀ v∈s, Box (A:K) (x' v)) :
    ∃ i : Fin 3, ∃ z ∈ s, s.length^2 ≤ 2*d*3*(3*J)*count l (fun e => Hits l L M i e z) := by
  let active := fun e => ∃ i : Fin 3, high s l L M J i e
  let F := select l (fun e => ¬active e)
  have sl : F.Sublist l := List.filter_sublist
  have cost : s.length^2 ≤ 2*d*count l active := by
    rw [Nat.pow_two]
    apply Nat.le_of_not_gt
    intro low
    have cheap : s.length*s.length ≤ 2*d*F.length := by
      rw [← cntSplit l active,Nat.mul_add] at den
      change s.length*s.length ≤ d*count l active + d*F.length at den
      rw [Nat.mul_assoc] at low ⊢
      omega
    have g := fr.restrict (List.Sublist.refl _) sl (fun _ h => fr.g.vertices _ (sl.subset h))
    have bad := claim (Z:=Z) size cheap g thin (fun _ h => sh _ (sl.subset h))
      (fun _ h _ j => gap _ (sl.subset h) _ (sl.subset j)) bx
      (farSet s F l L M) (farEnough sl g.g.vertices)
    let k := s.length / (3*J)
    have each (i : Fin 3) : (trail s F l L M i).length ≤ s.length*k := by
      apply trailCap
      intro e he
      apply (Nat.le_div_iff_mul_le (by omega : 0<3*J)).mpr
      rw [Nat.mul_comm]
      exact Nat.le_of_not_gt (fun h => (selected.mp he).2 ⟨i,h⟩)
    have raw : (farSet s F l L M).length ≤ 3*(s.length*k) := by
      unfold farSet
      rw [List.length_append,List.length_append]
      have := each 0;have := each 1;have := each 2
      omega
    have cost : 3*J*k ≤ s.length := Nat.mul_div_le _ _
    have eq : J*(3*(s.length*k)) = s.length*(3*J*k) := by ac_rfl
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left J raw)
      (eq.symm ▸ Nat.mul_le_mul_left s.length cost)) bad
  have sz : 0 < s.length := Nat.lt_of_lt_of_le pos size
  have hp := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos (n:=2) sz) cost)
  have idx : ∀ i : Fin 3, i ∈ ([0,1,2] : List (Fin 3)) := by decide
  obtain ⟨i,_,many⟩ := witness (Q:=high s l L M J)
    (fun _ _ ⟨i,h⟩ => ⟨i,idx i,h⟩) hp
  let T := select l (high s l L M J i)
  have t : T.Sublist l := List.filter_sublist
  have each : ∀ e ∈ T, s.length ≤ 3*J*count s (Hits l L M i e) :=
    fun _ h => Nat.le_of_lt (selected.mp h).2
  obtain ⟨z,hz,pay⟩ := batch s T _ sz each
  have p : count T (fun e => Hits l L M i e z) ≤ count l (fun e => Hits l L M i e z) :=
    (t.filter _).length_le
  refine ⟨i,z,hz,?_⟩
  rw [Nat.mul_assoc (2*d*3),Nat.mul_assoc (2*d)]
  exact Nat.le_trans cost (Nat.mul_le_mul_left _ (Nat.le_trans many
    (Nat.mul_le_mul_left _ (Nat.le_trans pay (Nat.mul_le_mul_left _ p)))))

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.crowded
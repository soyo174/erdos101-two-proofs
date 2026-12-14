import ApertureDiffuse101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]


def slots (s : List V) (u : V → List E) := s.flatMap fun i => (u i).map fun e => (i,e)
variable {s : List V} {u : V → List E} {L : Nat} {a : V → E → K×K}
  {w : E → K} {v : V → K×K} {t : List T}

theorem in_slots {z} : z ∈ slots s u ↔ z.1 ∈ s ∧ z.2 ∈ u z.1 := by
  cases z
  simp [slots]

def glimpse (a : V → E → K×K) (v : V → K×K) (p : V×E) := dot (a p.1 p.2) (v p.1)
def mix (t : List T) (b : T → V → K×K) (c : T → K) (i : V) : K×K :=
  (tot t (fun j => c j * (b j i).1),tot t (fun j => c j * (b j i).2))
def OnBasis (s : List V) (u : V → List E) (a : V → E → K×K)
    (w : E → K) (t : List T) (b : T → V → K×K) :=
  Orthogonal (slots s u) t (fun p => w p.2) (fun j => glimpse a (b j))

section
omit [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem along (s : List V) (u : V → List E) (f : V×E → K) :
    tot (slots s u) f = tot s (fun i => tot (u i) (fun e => f (i,e))) := by
  have app (l l' : List (V×E)) : tot (l++l') f = tot l f + tot l' f := by
    induction l with
    | nil => rw [List.nil_append,tn];grind
    | cons j l h => rw [List.cons_append,tc,tc,h];grind
  have mp (i : V) (l : List E) : tot (l.map (fun e => (i,e))) f =
      tot l (fun e => f (i,e)) := by
    induction l <;> simp_all only [List.map_nil,List.map_cons,tc,tn]
  induction s with
  | nil => simp [slots]
  | cons i s ih =>
    unfold slots at *
    rw [List.flatMap_cons,app,mp,ih,tc]

theorem at_mix (t : List T) (b : T → V → K×K) (c : T → K) (i : V) (z : K×K) :
    dot z (mix t b c i) = tot t (fun j => c j * dot z (b j i)) := by
  unfold dot mix
  simp only
  rw [←distribute,←distribute,←plus]
  apply same;intros;grind

theorem mixed {b : T → V → K×K} (motion : ∀ j ∈ t, Motion s u a (b j)) (c : T → K) :
    Motion s u a (mix t b c) := by
  intro e
  simp only [at_mix]
  rw [swap (ends s u e) t,same (g:=fun _ => 0) (by
    intro j hj
    rw [distribute,motion j hj e];grind),const];grind

theorem norm_mix {b : T → V → K×K} (nd : t.Nodup) (ort : OnBasis s u a w t b)
    (c : T → K) :
    budget s u w a (mix t b c) = tot t (fun j => (c j)^2) := by
  have k := parseval nd ort c
  rw [along] at k
  unfold budget energy
  simp only [at_mix]
  exact k
end

/-- For the same positive weights, all orthonormal motion families are small.
No angular margin uniform over the input family is required. -/
theorem Mesh.kernel (h : Mesh s u L a) (pl : 0 < L) (cp : Supremum K) :
    ∃ w : E → K, Allowed w ∧ ∀ (T : Type) (t : List T) (b : T → V → K×K),
      t.Nodup → (∀ j ∈ t, Motion s u a (b j)) → OnBasis s u a w t b →
      (t.length : K) * (L:K) ≤ 512 * (s.length:K) := by
  obtain ⟨w,p,hp⟩ := h.scale pl cp
  refine ⟨w,p,?_⟩
  intro T t b nd mv ort
  let cost := fun z : V×E => 256 * lev (u z.1) w (a z.1) z.2
  have total : tot (slots s u) cost = 512 * (s.length:K) := by
    rw [along]
    unfold cost
    rw [same (g:=fun _ => 256*2) (by
      intro i hi
      simp only
      rw [distribute,trace_lev (h.invert pl p hi)]),const];grind
  rw [←total]
  apply bessel ort
  · intro z hz
    have k := lev_nonneg p (h.invert pl p (in_slots.mp hz).1) z.2
    unfold cost
    exact OrderedRing.mul_nonneg (by grind) k
  · intro c z hz
    obtain ⟨hi,_⟩ := in_slots.mp hz
    have x := h.local_cost pl p hp (mixed mv c) hi
    rw [norm_mix nd ort] at x
    have k := h.invert pl p hi
    have o := lever p k z.2 (mix t b c z.1)
    rw [at_mix] at o
    have α := OrderedRing.mul_le_mul_of_nonneg_left o (show (0:K) ≤ (L:K) by grind)
    have β := OrderedRing.mul_le_mul_of_nonneg_left x (lev_nonneg p k z.2)
    unfold glimpse cost
    grind

end
end Aperture101.Variation

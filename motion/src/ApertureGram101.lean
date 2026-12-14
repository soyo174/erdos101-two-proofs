import ApertureBalance101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]


def dot (p v : K×K) := p.1*v.1 + p.2*v.2
def wedge (p q : K×K) := p.1*q.2 - p.2*q.1
def energy (t : List E) (w : E → K) (g : E → K×K) (v : K×K) :=
  tot t (fun e => w e * (dot (g e) v)^2)
def xx (t : List E) (w : E → K) (g : E → K×K) := tot t (fun e => w e * (g e).1^2)
def xy (t : List E) (w : E → K) (g : E → K×K) := tot t (fun e => w e * ((g e).1*(g e).2))
def yy (t : List E) (w : E → K) (g : E → K×K) := tot t (fun e => w e * (g e).2^2)

def det (t : List E) (w : E → K) (g : E → K×K) :=
  xx t w g * yy t w g - (xy t w g)^2
def gap (t : List E) (w : E → K) (g : E → K×K) (p : K×K) :=
  yy t w g * p.1^2 - 2*xy t w g * p.1 * p.2 + xx t w g * p.2^2
def lev (t : List E) (w : E → K) (g : E → K×K) (e : E) :=
  (w e * gap t w g (g e)) / det t w g

variable {t : List E} {w : E → K} {g : E → K×K}

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem form (t : List E) (w : E → K) (g : E → K×K) (v : K×K) :
    energy t w g v = xx t w g * v.1^2 + 2*xy t w g * v.1 * v.2 + yy t w g * v.2^2 := by
  unfold energy xx xy yy
  rw [same (g:=fun e => v.1^2*(w e*(g e).1^2) + (2*v.1*v.2)*(w e*((g e).1*(g e).2))
    + v.2^2*(w e*(g e).2^2)) (by intros; unfold dot; grind)]
  simp only [plus,distribute]
  grind

theorem gap_eq (t : List E) (w : E → K) (g : E → K×K) (p : K×K) :
    gap t w g p = tot t (fun e => w e * (wedge p (g e))^2) := by
  unfold gap xx xy yy
  rw [same (s:=t) (f:=fun e => w e * (wedge p (g e))^2)
    (g:=fun e => p.1^2*(w e*(g e).2^2) - (2*p.1*p.2)*(w e*((g e).1*(g e).2))
      + p.2^2*(w e*(g e).1^2)) (by intros; unfold wedge; grind)]
  simp only [plus,minus,distribute]
  grind

theorem trace (t : List E) (w : E → K) (g : E → K×K) :
    tot t (fun e => w e * gap t w g (g e)) = 2*det t w g := by
  rw [same (g:=fun e => yy t w g * (w e*(g e).1^2) - (2*xy t w g) * (w e*((g e).1*(g e).2))
    + xx t w g * (w e*(g e).2^2)) (by intros; unfold gap; grind)]
  simp only [plus,minus,distribute]
  unfold det xx xy yy
  grind
end

theorem gap_pos (p : Allowed w) (t : List E) (g : E → K×K) (z : K×K) :
    0 ≤ gap t w g z := by
  rw [gap_eq]
  exact nn fun e _ => OrderedRing.mul_nonneg (Std.le_of_lt (p e).1) OrderedRing.sq_nonneg

theorem pair_cost (p : Allowed w) {e f : E} (he : e ∈ t) (hf : f ∈ t) :
    w e * w f * (wedge (g e) (g f))^2 ≤ 2*det t w g := by
  rw [← trace]
  have m : w e * gap t w g (g e) ≤ tot t (fun i => w i * gap t w g (g i)) :=
    single (fun i _ => OrderedRing.mul_nonneg (Std.le_of_lt (p i).1) (gap_pos p _ _ _)) he
  rw [gap_eq t w g (g e)] at m
  rw [Semiring.mul_assoc]
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
    (single (f:=fun i => w i * (wedge (g e) (g i))^2) (fun i _ => OrderedRing.mul_nonneg (Std.le_of_lt (p i).1) OrderedRing.sq_nonneg) hf)
    (Std.le_of_lt (p e).1)) m

theorem couch (t : List E) (w : E → K) (g : E → K×K) (v p : K×K) :
    det t w g * (dot p v)^2 ≤ gap t w g p * energy t w g v := by
  rw [form]
  have := OrderedRing.sq_nonneg (a:=p.1 * (xy t w g * v.1 + yy t w g * v.2)
    - p.2*(xx t w g * v.1 + xy t w g * v.2))
  unfold det dot gap
  grind


theorem change_one (w f : E → K) (t : List E) (nd : t.Nodup) (e : E) :
    2 * (tot t (fun i => w i*f i) - tot t (fun i => slash w e i*f i)) =
      if e ∈ t then w e*f e else 0 := by
  rw [← minus,← distribute,← diagonal nd (fun i => w i*f i) e]
  apply same
  intro i _
  unfold slash
  split <;> grind

theorem delta (w : E → K) (t : List E) (nd : t.Nodup) (g : E → K×K) (e : E) :
    2*(det t w g - det t (slash w e) g) =
      if e ∈ t then w e * gap t w g (g e) else 0 := by
  have a := change_one w (fun i => (g i).1^2) t nd e
  have b := change_one w (fun i => (g i).1*(g i).2) t nd e
  have c := change_one w (fun i => (g i).2^2) t nd e
  unfold det gap xx xy yy
  split <;> grind

theorem lev_nonneg (p : Allowed w) (dp : 0 < det t w g) (e : E) :
    0 ≤ lev t w g e :=
  div_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt (p e).1) (gap_pos p _ _ _)) dp

theorem lever (p : Allowed w) (dp : 0 < det t w g) (e : E) (v : K×K) :
    w e * (dot (g e) v)^2 ≤ lev t w g e * energy t w g v := by
  apply drop_right dp
  have b := OrderedRing.mul_le_mul_of_nonneg_left (couch t w g v (g e)) (Std.le_of_lt (p e).1)
  have x : lev t w g e * det t w g = w e * gap t w g (g e) := div_ok dp
  rw [show lev t w g e * energy t w g v * det t w g = lev t w g e * det t w g * energy t w g v by grind,x]
  grind

theorem trace_lev (dp : 0 < det t w g) :
    tot t (lev t w g) = 2 := by
  have : det t w g * tot t (lev t w g) = det t w g * 2 := by
    rw [← distribute,same (g:=fun e => w e * gap t w g (g e)) (by
      intro e _
      rw [show det t w g * lev t w g e = lev t w g e * det t w g by grind]; exact div_ok dp),trace]
    grind
  grind

end
end Aperture101.Variation

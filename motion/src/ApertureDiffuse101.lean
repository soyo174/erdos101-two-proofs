import ApertureSpread101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]


variable {s : List V} {u : V → List E} {L : Nat} {a : V → E → K×K}
  {w : E → K} {v : V → K×K}

theorem cauchy (s : List V) (x : V → K) :
    (tot s x)^2 ≤ (s.length:K) * tot s (fun i => (x i)^2) := by
  match s with
  | [] => simp;grind
  | i::s =>
    let t := i::s
    let c := tot t x
    let n : K := t.length
    have p : 0 < n := by unfold n t; simp;grind
    have h : 0 ≤ tot t (fun i => (n*x i-c)^2) := nn fun _ _ => OrderedRing.sq_nonneg
    rw [same (g:=fun i => n^2*(x i)^2 - 2*n*c*x i + c^2) (by intros;grind),
      plus,minus,distribute,distribute,const] at h
    apply drop_left p
    change 0 ≤ n^2*tot t (fun i => (x i)^2) - 2*n*c*c + n*c^2 at h
    change n*c^2 ≤ n*(n*tot t (fun i => (x i)^2))
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem part_sum (s : List V) (p : V → Prop) (x : V → K) :
    tot (Net.part s p) x = tot s (fun i => if p i then x i else 0) := by
  unfold Net.part
  induction s with
  | nil => simp
  | cons i s h => by_cases hi : p i <;> simp [hi,h] <;> grind

theorem isolate {x : V → K} (nd : s.Nodup) {i : V} (hi : i ∈ s)
    (zero : tot s x = 0) (cap : s.length ≤ 4) :
    (x i)^2 ≤ 4*tot s (fun j => if j=i then 0 else (x j)^2) := by
  let y := fun j => if j=i then 0 else x j
  have h : tot s y = -x i := by
    rw [same (f:=y) (g:=fun j => x j - (if j=i then x j else 0)) (by
      intro j _;unfold y;split <;> grind),minus,diagonal nd x i,if_pos hi,zero]
    grind
  have t := cauchy s y
  rw [h,same (f:=fun j => (y j)^2) (g:=fun j => if j=i then 0 else (x j)^2)
    (by intro j _;unfold y;split <;> grind)] at t
  have nn' : 0 ≤ tot s (fun j => if j=i then 0 else (x j)^2) :=
    nn fun j _ => by split;exact Std.le_refl _;exact OrderedRing.sq_nonneg
  have small : (s.length:K) ≤ 4 := by
    have : s.length=0 ∨ s.length=1 ∨ s.length=2 ∨ s.length=3 ∨ s.length=4 := by omega
    rcases this with h|h|h|h|h <;> rw [h] <;> grind
  have r := OrderedRing.mul_le_mul_of_nonneg_right small nn'
  grind

def Motion (s : List V) (u : V → List E) (a : V → E → K×K) (v : V → K×K) :=
  ∀ e, tot (ends s u e) (fun i => dot (a i e) (v i)) = 0

def budget (s : List V) (u : V → List E) (w : E → K) (a : V → E → K×K) (v : V → K×K) :=
  tot s (fun i => energy (u i) w (a i) (v i))

theorem energy_nn (t : List E) (p : Allowed w) (g : E → K×K) (z : K×K) :
    0 ≤ energy t w g z :=
  nn fun e _ => OrderedRing.mul_nonneg (Std.le_of_lt (p e).1) OrderedRing.sq_nonneg

def Priced (s : List V) (u : V → List E) (L : Nat) (w : E → K) (a : V → E → K×K) :=
  ∀ i ∈ s, ∀ e ∈ u i, (L:K) * lev (u i) w (a i) e ≤ 64

theorem Mesh.paid (h : Mesh s u L a) (pl : 0 < L) (p : Allowed w) (m : Priced s u L w a)
    {i : V} (hi : i ∈ s) {e : E} (he : e ∈ u i) :
    (L:K) * (w e * (dot (a i e) (v i))^2) ≤ 64*energy (u i) w (a i) (v i) := by
  have b := OrderedRing.mul_le_mul_of_nonneg_left (lever p (h.invert pl p hi) e (v i))
    (show 0 ≤ (L:K) by grind)
  have r := OrderedRing.mul_le_mul_of_nonneg_right (m i hi e he) (energy_nn (u i) p (a i) (v i))
  grind


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem singleton_cost {t : List E} (nd : t.Nodup) {P : E → Prop} [DecidablePred P]
    (atMost : ∀ i ∈ t, ∀ j ∈ t, P i → P j → i = j) {b : K} (bp : 0 ≤ b)
    {f : E → K} (fu : ∀ i ∈ t, P i → f i ≤ b) :
    tot t (fun i => if P i then f i else 0) ≤ b := by
  by_cases ex : ∃ i ∈ t, P i
  · obtain ⟨i,hi,pi⟩ := ex
    rw [same (g:=fun j => if j=i then f j else 0) (by
      intro j hj
      have iff : P j ↔ j=i := ⟨fun h => atMost _ hj _ hi h pi, by rintro rfl; exact pi⟩
      simp only [iff]),diagonal nd f i,if_pos hi]
    exact fu i hi pi
  · rw [same (g:=fun _ => 0) (by
      intro j hj
      exact if_neg (fun h => ex ⟨j,hj,h⟩)),const]
    grind

def send (u : V → List E) (w : E → K) (a : V → E → K×K) (v : V → K×K)
    (L : Nat) (i : V) (e : E) (j : V) :=
  if e ∈ u j ∧ j≠i then (L:K)*(w e*(dot (a j e) (v j))^2) else 0

theorem Mesh.whole (h : Mesh s u L a) (p : Allowed w) (mv : Motion s u a v)
    {i : V} (hi : i ∈ s) {e : E} (he : e ∈ u i) :
    (L:K)*(w e*(dot (a i e) (v i))^2) ≤ 4*tot s (send u w a v L i e) := by
  have ij : i ∈ ends s u e := Net.mem.mpr ⟨hi,he⟩
  have pay := isolate (Net.cell h.labels) ij (mv e) (h.scarce e)
  have r := OrderedRing.mul_le_mul_of_nonneg_left pay
    (OrderedRing.mul_nonneg (show 0 ≤ (L:K) by grind) (Std.le_of_lt (p e).1))
  have eq : tot s (send u w a v L i e) =
      (L:K)*w e*tot (ends s u e) (fun j => if j=i then 0 else (dot (a j e) (v j))^2) := by
    unfold ends
    rw [part_sum,←distribute]
    apply same
    intro j _
    unfold send
    by_cases g : e∈u j <;> by_cases k : j=i <;> simp [g,k] <;> grind
  rw [eq]
  unfold ends
  grind

theorem Mesh.local_cost (h : Mesh s u L a) (pl : 0 < L) (p : Allowed w)
    (m : Priced s u L w a) (mv : Motion s u a v)
    {i : V} (hi : i ∈ s) :
    (L:K) * energy (u i) w (a i) (v i) ≤ 256*budget s u w a v := by
  have claim (j) (hj : j ∈ s) :
      tot (u i) (fun e => send u w a v L i e j) ≤ 64 * energy (u j) w (a j) (v j) := by
    unfold send
    refine singleton_cost (P:=fun e => e ∈ u j ∧ j ≠ i) (h.rows _ hi) ?_ (OrderedRing.mul_nonneg (show (0:K) ≤ 64 by grind) (energy_nn _ p _ _)) ?_
    · intro e he f hf hij hjf
      exact h.unique i hi j hj hij.2.symm e he f hf hij.1 hjf.1
    · intro e _ k
      exact h.paid pl p m hj k.1
  have s1 := mono (s:=u i) (fun e he => h.whole p mv hi he)
  rw [distribute,distribute,swap (u i) s] at s1
  have s2 := mono claim
  rw [distribute] at s2
  unfold budget energy
  unfold energy at s2
  grind

end
end Aperture101.Variation

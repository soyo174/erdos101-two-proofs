import ApertureNet101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K]

variable {s : List V} {t : List E}

/-- Finite scalar and product sums. All fields may be abstract ordered fields. -/
def tot (s : List V) (f : V → K) := (s.map f).sum
def vol (s : List V) (f : V → K) := (s.map f).prod

@[simp] theorem tn (f : V → K) : tot [] f = 0 := rfl
@[simp] theorem tc (i : V) (s : List V) (f : V → K) :
    tot (i::s) f = f i + tot s f := by simp [tot]
@[simp] theorem vn (f : V → K) : vol [] f = 1 := rfl
@[simp] theorem vc (i : V) (s : List V) (f : V → K) :
    vol (i::s) f = f i * vol s f := by simp [vol]

theorem distribute (s : List V) (a : K) (f : V → K) :
    tot s (fun i => a*f i) = a * tot s f := by
  induction s <;> simp_all <;> grind

theorem plus (s : List V) (f g : V → K) :
    tot s (fun i => f i + g i) = tot s f + tot s g := by
  induction s <;> simp_all <;> grind

theorem swap (s : List V) (t : List E) (f : V → E → K) :
    tot s (fun i => tot t (f i)) = tot t (fun j => tot s (fun i => f i j)) := by
  induction s with
  | nil => simp only [tn]; induction t with
    | nil => rfl
    | cons e t ih => rw [tc,←ih]; grind
  | cons i s h => simp only [tc,h,plus]

theorem minus (s : List V) (f g : V → K) :
    tot s (fun i => f i - g i) = tot s f - tot s g := by
  induction s <;> simp_all <;> grind

theorem const (s : List V) (a : K) : tot s (fun _ => a) = (s.length:K) * a := by
  induction s <;> simp_all <;> grind

theorem same {f g : V → K} (h : ∀ i ∈ s, f i = g i) : tot s f = tot s g := by
  induction s <;> simp_all

theorem diagonal (nd : s.Nodup) (f : V → K) (x : V) :
    tot s (fun i => if i = x then f i else 0) = if x ∈ s then f x else 0 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    simp only [tc,ih n,List.mem_cons]; grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem mono {f g : V → K} (h : ∀ i ∈ s, f i ≤ g i) : tot s f ≤ tot s g := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.forall_mem_cons,tc] at *
    have := ih h.2; grind

theorem nn {f : V → K} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ tot s f := by
  have p := mono (f:=fun _ => 0) h
  rw [const] at p; grind

theorem single {f : V → K} (h : ∀ i ∈ s, 0 ≤ f i) {x : V} (hx : x ∈ s) : f x ≤ tot s f := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    simp only [List.forall_mem_cons,tc] at h ⊢
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := nn h.2; grind
    · have := ih h.2 hx; grind

omit [Std.LawfulOrderLT K] in
theorem posVol {f : V → K} (h : ∀ i ∈ s, 0 < f i) : 0 < vol s f := by
  induction s with
  | nil => exact OrderedRing.zero_lt_one
  | cons i s ih =>
    simp only [List.forall_mem_cons,vc] at *
    exact OrderedRing.mul_pos h.1 (ih h.2)


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem square_sum (s : List V) (t : List E) (w : V → K) (a : E → V → K)
    (c : E → K) :
    tot s (fun i => w i * (tot t (fun e => c e * a e i))^2) =
      tot t (fun e => c e * tot t (fun f => c f *
         tot s (fun i => w i * a e i * a f i))) := by
  let b (i : V) := tot t (fun e => c e * a e i)
  have one (i : V) :
      w i * (b i)^2 = tot t (fun e => c e * tot t (fun f =>
        c f * (w i * a e i * a f i))) := by
    have two (e : E) : c e * tot t (fun f => c f * (w i * a e i * a f i)) =
        (w i*b i) * (c e*a e i) := by
      rw [same (s:=t) (g:=fun f => (w i*a e i)*(c f*a f i)) (f:=fun f => c f * (w i * a e i * a f i))
        (by intros; grind),distribute]
      unfold b; grind
    rw [same (fun e _ => two e),distribute]; unfold b; grind
  rw [same (s:=s) (fun i _ => one i),swap s t]
  apply same
  intro e _
  rw [distribute,swap s t]
  simp only [distribute]

def Orthogonal (s : List V) (t : List E) (w : V → K) (a : E → V → K) :=
  ∀ e ∈ t, ∀ f ∈ t, tot s (fun i => w i * a e i * a f i) = if f = e then 1 else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem parseval {w : V → K} {a : E → V → K} (nd : t.Nodup)
    (orth : Orthogonal s t w a) (c : E → K) :
    tot s (fun i => w i * (tot t (fun e => c e * a e i))^2) =
      tot t (fun e => (c e)^2) := by
  rw [square_sum]
  apply same
  intro e he
  have hh (f) (hf : f ∈ t) : c f * tot s (fun i => w i * a e i * a f i) =
      if f = e then c f else 0 := by
    rw [orth e he f hf]; split <;> grind
  rw [same hh,diagonal nd c e,if_pos he]; grind

/-- Bounded evaluation norm for each coordinate on the span of orthonormal
rows implies a trace bound on the number of rows. -/
theorem bessel {w h : V → K} {a : E → V → K} {d : K}
    (orth : Orthogonal s t w a) (hn : ∀ i ∈ s, 0 ≤ h i)
    (eval : ∀ c : E → K, ∀ i ∈ s,
      d*(w i * (tot t (fun e => c e * a e i))^2) ≤
        h i * tot t (fun e => (c e)^2)) :
    (t.length : K)*d ≤ tot s h := by
  have hit (i) (hi : i ∈ s) :
      tot t (fun e => d*(w i * (a e i)^2)) ≤ h i := by
    let b : K := tot t (fun e => (a e i)^2)
    have nn' : 0 ≤ b := nn fun _ _ => OrderedRing.sq_nonneg
    have aux := eval (fun e => a e i) i hi
    simp only [← Semiring.pow_two] at aux
    rw [distribute,distribute]
    change d*(w i*b) ≤ h i
    change d*(w i*b^2) ≤ h i*b at aux
    have x := hn i hi
    apply Classical.byContradiction
    intro no
    have bp : 0 < b := by
      by_cases hc : b=0
      · rw [hc] at no;grind
      · grind
    have := OrderedRing.mul_lt_mul_of_pos_right (show h i < d*(w i*b) by grind) bp
    grind
  have h1 := mono hit
  rw [swap s t] at h1
  have eq (e) (he : e ∈ t) : tot s (fun i => d*(w i * (a e i)^2)) = d := by
    have r := orth e he e he
    rw [if_pos rfl] at r
    rw [distribute,same (g:=fun i => w i*a e i*a e i) (by intros; grind),r];grind
  rwa [same eq,const] at h1

end
end Aperture101.Variation

import ApertureNimbusDust101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
open ProbabilityTheory
open Burst.Meter (Cards)
variable {Q : Type} {J : Type}
open Variation (tot)
open Burst.Meter (loading)
variable {s : List V} {t : List (Quad V)} {cs : List (List (Quad V))}
  {X : V → ℝ} {W : Quad V → Plane} {B m u : ℕ} {ε : ℝ}

theorem weight_if (l : List J) (b : ℝ) (p : J → Prop) [DecidablePred p] :
    tot l (fun j => if p j then b else 0) = b*(count l p : ℝ) := by
  classical
  induction l with
  | nil => simp [count]
  | cons a l ih =>
    by_cases e : p a <;> simp [e,ih,count,mul_add,add_comm]

theorem tabulate (l : List J) (a : J → V) (h : ∀j∈l, a j ∈ s) (w : V → ℝ)
    (good : ∀i∈s, 0 ≤ w i) :
    tot l (fun j => w (a j)) ≤ tot s (fun i => w i * count l (fun j => a j=i)) := by
  classical
  let F (j : J) (i : V) := if a j = i then w i else 0
  calc
    _ ≤ tot l (fun j => tot s (F j)) := by
      apply Variation.mono
      intro j p
      have n (i) (r : i ∈ s) : 0 ≤ F j i := by
        unfold F
        split <;> [exact good _ r; exact le_rfl]
      simpa only [F,↓reduceIte] using Variation.single n (h j p)
    _ = _ := by
      rw [Variation.swap l s F]
      exact Variation.same fun i _ => weight_if l (w i) (fun j => a j=i)

theorem cost_bound (s : List V) (w : V × V → ℝ) (n : ∀i∈s ×ˢ s,0 ≤ w i)
    (c : List (Quad V)) (h : ∀e∈c,e.a∈s) :
    (c.length:ℝ)⁻¹ * tot (c ×ˢ c) (fun p => w (p.1.a,p.2.a)) ≤
      tot (s ×ˢ s) (fun p => w p * loading ℝ c p.1 p.2) := by
  have b := tabulate (s:=s ×ˢ s) (c ×ˢ c) (fun j => (j.1.a,j.2.a))
    (fun _ e => List.mem_product.mpr ⟨h _ (List.mem_product.mp e).1,h _ (List.mem_product.mp e).2⟩) w n
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (c.length:ℝ)⁻¹)).trans ?_
  rw [←Variation.distribute]
  apply Variation.mono
  rintro ⟨i,j⟩ hj
  have z : count (c ×ˢ c) (fun p => (p.1.a,p.2.a)=(i,j)) =
      count c (fun p => p.a=i) * count c (fun p => p.a=j) := by
    simpa only [Prod.mk.injEq] using count_cross c c (fun p => p.a=i) (fun p => p.a=j)
  rw [z,Nat.cast_mul,←mul_assoc,mul_comm ((c.length : ℝ)⁻¹),
    mul_assoc,mul_comm ((c.length : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Burst.Meter.load_first ℝ c i j) (n _ hj)

theorem net_abs (a : ℝ) : Net.rad a = |a| := by
  unfold Net.rad
  split
  · exact (abs_of_nonpos ‹_›).symm
  · exact (abs_of_nonneg (by linarith)).symm

theorem cost_total (cards : Cards s t X W B m u ε cs)
    (h : ∀ e∈t, e.a∈s) (w : V × V → ℝ) (n : ∀i∈s ×ˢ s,0 ≤ w i)
    (a : ℝ) (ap : 0 < a) (au : 1 ≤ (u:ℝ)*a) :
    tot cs (fun c => (c.length:ℝ)⁻¹ * tot (c ×ˢ c) (fun p =>
      max (|X p.2.a-X p.1.a|-a) 0 * w (p.1.a,p.2.a))) ≤
    (B:ℝ) * tot (s ×ˢ s) w := by
  let z (p : V × V) := max (|X p.2-X p.1|-a) 0 * w p
  have nz (i) (q : i ∈ s ×ˢ s) : 0 ≤ z i := mul_nonneg (le_max_right _ _) (n _ q)
  let F (c : List (Quad V)) (p : V × V) := z p * loading ℝ c p.1 p.2
  calc
    _ ≤ tot cs (fun c => tot (s ×ˢ s) (F c)) := by
      refine Variation.mono fun c hc => cost_bound s z nz c ?_
      exact fun e he => h _ (cards.sub (List.mem_flatten.mpr ⟨c,hc,he⟩))
    _ ≤ _ := by
      rw [Variation.swap cs (s ×ˢ s) F, ←Variation.distribute (s ×ˢ s) (B:ℝ)]
      apply Variation.mono
      rintro ⟨i,j⟩ hj
      have hj' := List.mem_product.mp hj
      have np := n (i,j) hj
      dsimp [F,z]
      rw [Variation.distribute]
      by_cases ox : |X j-X i| ≤ a
      · rw [max_eq_right (sub_nonpos.mpr ox),zero_mul,zero_mul]
        exact mul_nonneg (by positivity) np
      have c := cards.angular i hj'.1 j hj'.2 (by
        rw [net_abs]
        exact au.trans (mul_le_mul_of_nonneg_left (le_of_not_ge ox) (by positivity)))
      rw [net_abs] at c
      have d : max (|X j-X i|-a) 0 * tot cs (fun k => loading ℝ k i j) ≤ B := by
        by_cases hp : 0 ≤ tot cs (fun k => loading ℝ k i j)
        · exact (mul_le_mul_of_nonneg_right (max_le (sub_le_self _ ap.le) (abs_nonneg _)) hp).trans c
        exact (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (le_of_not_ge hp)).trans (by positivity)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right d np

end
end Aperture101.Motion.Nimbus

import ApertureBessel101
/- Finite, division-free alternating expansion over functions on rows. -/
namespace Aperture101.Cofactor
open Lean.Grind Classical Variation
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I J K A V : Type} [Field K]


def ext (z : I → K) (F : List I → K) : List I → K
  | [] => 0
  | r::t => z r * F t - ext z (fun w => F (r::w)) t

def det (g : J → I → K) : List J → List I → K
  | [] => fun r => if r=[] then 1 else 0
  | j::s => ext (g j) (det g s)

variable {g : J → I → K} {s : List J}

theorem ext_neg (z : I → K) (F : List I → K) (t : List I) :
    ext z (fun u => -F u) t = -ext z F t := by
  induction t generalizing F with
  | nil => rw [ext,ext];grind
  | cons r t h =>
    rw [ext,ext,h (fun w => F (r::w))];grind


theorem ext_linear (z : I → K) (F G : List I → K) (c : K) (t : List I) :
    ext z (fun u => c * F u - G u) t = c * ext z F t - ext z G t := by
  induction t generalizing F G with
  | nil => rw [ext,ext,ext];grind
  | cons r t h =>
    rw [ext,ext,ext,h (fun w => F (r::w)) (fun w => G (r::w))];grind

theorem ext_start (z v : I → K) (F : List I → K) (r : I) (t : List I) :
    ext z (ext v F) (r::t) =
      z r * ext v F t - v r * ext z F t + ext z (ext v (fun w => F (r::w))) t := by
  rw [ext]
  have e : (fun w => ext v F (r::w)) = (fun w => v r * F w - ext v (fun b => F (r::b)) w) := by
    funext w;rw [ext]
  rw [e,ext_linear];grind

theorem ext_swap (z v : I → K) (F : List I → K) (t : List I) :
    ext z (ext v F) t = -ext v (ext z F) t := by
  induction t generalizing F with
  | nil => rw [ext,ext];grind
  | cons r t h => rw [ext_start,ext_start,h];grind

theorem ext_self (z : I → K) (F : List I → K) (t : List I) :
    ext z (ext z F) t = 0 := by
  induction t generalizing F with
  | nil => rw [ext]
  | cons r t h => rw [ext_start,h];grind

theorem dup (g : J → I → K) {j : J} (h : j∈s) (t : List I) :
    ext (g j) (det g s) t = 0 := by
  induction s generalizing t with
  | nil => contradiction
  | cons a s ih =>
    rw [det]
    rcases List.mem_cons.mp h with rfl | k
    · exact ext_self _ _ _
    · rw [ext_swap,show ext (g j) (det g s) = (fun _ => 0) from funext (ih k)]
      have zero (z : I→K) (r : List I) : ext z (fun _ => 0) r = 0 := by
        induction r <;> simp_all only [ext] <;> grind
      rw [zero];grind

theorem ext_sum (g : J → I → K) (s : List J) (c : J → K) (F : List I → K) (t : List I) :
    ext (fun r => tot s (fun j => c j * g j r)) F t =
      tot s (fun j => c j * ext (g j) F t) := by
  induction t generalizing F with
  | nil => simp only [ext,Semiring.mul_zero,const]
  | cons r t h =>
    rw [ext,h]
    rw [show tot s (fun j => c j * g j r) * F t = F t * tot s (fun j => c j * g j r) by grind,
      ← distribute,←minus]
    apply same
    intro j _
    rw [ext];grind

def Resolves (s : List J) (g : J → I → K) :=
  ∀ c:J → K, (∀ i, tot s (fun j => c j*g j i) = 0) → ∀ j∈s, c j = 0

theorem zero_of (g : J → I → K) (c : J → K) (h : ∀ i, tot s (fun j => c j*g j i) = 0)
    (bad : ∃ j∈s, c j ≠ 0) (t : List I) : det g s t = 0 := by
  induction s generalizing t with
  | nil => simp at bad
  | cons j s ih =>
    rw [det]
    by_cases h0 : c j=0
    · have hs : ∀ i, tot s (fun j => c j*g j i) = 0 := by
        intro i;have := h i;rw [tc,h0] at this;grind
      have v : ∃ k∈s, c k ≠ 0 := by grind
      rw [show det g s = (fun _ => 0) from funext (ih hs v)]
      induction t <;> simp_all only [ext] <;> grind
    · have x := ext_sum g (j::s) c (det g s) t
      rw [show (fun i => tot (j::s) (fun k => c k*g k i)) = (fun _ => 0) from funext h,tc,
        same (s:=s) (g:=fun _ => 0) (by intro k hk;rw [dup g hk];grind),const] at x
      have zero (F : List I → K) : ext (fun _ => 0) F t = 0 := by
        clear x
        induction t generalizing F with
        | nil => rw [ext]
        | cons j t ih => rw [ext,ih];grind
      rw [zero] at x
      grind


theorem ext_tail (g : J → I → K) (s : List J) (z : I → K) (F : List I → K)
    (expand : ∀ t, ∃ c : J → K, ∀ i, F (i::t) = tot s (fun j => c j * g j i))
    (t : List I) :
    ∃ c : J → K, ∀ i, ext z (fun w => F (i::w)) t = tot s (fun j => c j * g j i) := by
  suffices h : ∀ r, ∃ c : J → K, ∀ i,
      ext z (fun w => F (i::(r++w))) t = tot s (fun j => c j * g j i) from h []
  induction t with
  | nil =>
    intro r
    refine ⟨fun _ => 0,?_⟩
    intro i; simp only [ext,Semiring.zero_mul,const,Semiring.mul_zero]
  | cons b t ih =>
    intro r
    obtain ⟨c,ec⟩ := expand (r++t)
    obtain ⟨d,ed⟩ := ih (r++[b])
    refine ⟨fun j => z b*c j-d j,?_⟩
    intro i
    specialize ed i
    simp only [List.append_assoc,List.cons_append,List.nil_append] at ed
    rw [ext,ec,ed,←distribute,←minus]
    apply same;intros;grind

theorem adv (g : J → I → K) {s : List J} {j : J} (hj : j∉s) (z : K) (c : J → K) (i : I) :
    tot (j::s) (fun k => (if k=j then z else c k) * g k i) =
      z*g j i + tot s (fun k => c k*g k i) := by
  rw [tc,if_pos rfl,same (s:=s) (g:=fun k => c k*g k i) (by
    intro k hk
    rw [if_neg (show k≠j by grind)])]

theorem expand (g : J → I → K) (nd : s.Nodup)
    (t : List I) :
    ∃ c : J → K, ∀ i, det g s (i::t) = tot s (fun j => c j * g j i) := by
  induction s generalizing t with
  | nil =>
    -- The determinant on an empty column list is zero for nonempty rows.
    refine ⟨fun _ => 0,?_⟩
    intro i
    simp [det]
  | cons j s h =>
    obtain ⟨ns,n⟩ := List.nodup_cons.mp nd
    obtain ⟨c,ex⟩ := ext_tail g s (g j) (det g s) (h n) t
    refine ⟨fun k => if k=j then det g s t else -(c k),?_⟩
    intro i
    rw [det,ext,ex,adv g ns _ (fun k => -c k) i,
      same (s:=s) (f:=fun k => -(c k) * g k i) (g:=fun k => (-1)*(c k * g k i))
        (by intros;grind),distribute]
    grind

theorem Resolves.tail {j : J} (h : Resolves (j::s) g) (hj : j∉s) :
    Resolves s g := by
  intro c eq k hk
  let d := fun p => if p=j then (0:K) else c p
  have e : ∀ i, tot (j::s) (fun p => d p * g p i) = 0 := by
    intro i
    unfold d
    rw [adv g hj,eq];grind
  simpa only [d,if_neg (show k≠j by grind)] using (h d e k (by simp [hk]))

theorem minor (g : J → I → K) (nd : s.Nodup) (h : Resolves s g) :
    ∃ t : List I, t.length=s.length ∧ det g s t ≠ 0 := by
  induction s with
  | nil => exact ⟨[],rfl,by rw [det];grind⟩
  | cons j s ih =>
    obtain ⟨ns,n⟩ := List.nodup_cons.mp nd
    obtain ⟨t,len,nz⟩ := ih n (h.tail ns)
    obtain ⟨c,ex⟩ := ext_tail g s (g j) (det g s) (expand g n) t
    apply Classical.byContradiction
    intro fail
    let d := fun k => if k=j then det g s t else -(c k)
    have eq (i) : tot (j::s) (fun k => d k*g k i) = 0 := by
      have ee : det g (j::s) (i::t)=0 :=
        Classical.byContradiction (fun ne => fail ⟨_,by simp [len],ne⟩)
      rw [det,ext,ex] at ee
      unfold d
      rw [adv g ns _ (fun k => -(c k)) i,
        same (s:=s) (f:=fun k => -(c k) * g k i) (g:=fun k => (-1)*(c k * g k i))
          (by intros;grind),distribute]
      grind
    have z := h d eq j (by simp)
    simp only [d,if_pos rfl] at z
    exact nz z

end
end Aperture101.Cofactor

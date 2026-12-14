import ApertureExterior101
namespace Aperture101.Cofactor
open Lean.Grind Classical Variation
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I J K A V : Type} [Field K]

inductive Linear (s : List (A→K)) : (A→K) → Prop
| zero : Linear s (fun _ => 0)
| atom : ∀ z∈s, Linear s z
| mul : ∀ (c : K) {f}, Linear s f → Linear s (fun i => c*f i)
| sub : ∀ {f g}, Linear s f → Linear s g → Linear s (fun i => f i-g i)

variable {s r : List (A→K)} {f g z : A → K}

theorem Linear.add (u : Linear s f) (v : Linear s g) : Linear s (fun i => f i+g i) := by
  rw [show (fun i => f i+g i)=(fun i => f i-(-1)*(g i)) by funext i;grind]
  exact u.sub (v.mul _)

theorem Linear.zero_nil (h : Linear ([] : List (A→K)) f) : ∀ i, f i=0 := by
  induction h with
  | zero => exact fun _ => rfl
  | atom z hz => contradiction
  | mul _ _ ih => intro i;simp only;rw [ih];grind
  | sub _ _ i j => intro a;simp only;rw [i,j];grind

theorem Linear.pop (h : Linear (z::s) f) :
    ∃ c : K, ∃ g : A→K, Linear s g ∧ ∀ i, f i = c*z i + g i := by
  induction h with
  | zero => exact ⟨0,_,.zero,by intros;grind⟩
  | atom x m =>
    rcases List.mem_cons.mp m with rfl|hx
    · exact ⟨1,_,.zero,by intros;grind⟩
    · exact ⟨0,_,.atom _ hx,by intros;grind⟩
  | mul t _ h =>
    obtain ⟨c,g,j,k⟩ := h
    refine ⟨t*c,_,j.mul t,?_⟩
    intro i;simp only;rw [k];grind
  | sub _ _ h h' =>
    obtain ⟨b,g,j,k⟩ := h
    obtain ⟨c,g',j',k'⟩ := h'
    refine ⟨b-c,_,j.sub j',?_⟩
    intro i;simp only;rw [k,k'];grind

def tensor (s r : List (A→K)) :=
  s.flatMap fun f => r.map (fun g => fun a => f a*g a)

theorem tensor_len (s r : List (A→K)) :
    (tensor s r).length = s.length*r.length := by
  unfold tensor
  induction s with
  | nil => simp
  | cons f s ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem Linear.tensor_atom (f0 : f∈s) (g0 : Linear r g) : Linear (tensor s r) (fun i => f i*g i) := by
  induction g0 with
  | zero =>
    rw [show (fun i => f i * 0)=(fun _ => 0) by funext i;grind]
    exact .zero
  | atom g m =>
    exact .atom _ (List.mem_flatMap.mpr ⟨f,f0,List.mem_map.mpr ⟨g,m,rfl⟩⟩)
  | @mul a g _ ih =>
    rw [show (fun i => f i * (a*g i))=(fun i => a*(f i*g i)) by funext i;grind]
    exact ih.mul _
  | @sub g h _ _ i j =>
    rw [show (fun i => f i * (g i-h i))=(fun i => f i*g i-f i*h i) by funext i;grind]
    exact i.sub j

theorem Linear.prod (u : Linear s f) (v : Linear r g) : Linear (tensor s r) (fun i => f i*g i) := by
  induction u with
  | zero =>
    rw [show (fun i => 0*g i)=(fun _ => 0) by funext i;grind]
    exact .zero
  | atom _ m => exact tensor_atom m v
  | @mul a f _ ih =>
    rw [show (fun i => a*f i*g i)=(fun i => a*(f i*g i)) by funext i;grind]
    exact ih.mul _
  | @sub f h _ _ i j =>
    rw [show (fun i => (f i-h i)*g i)=(fun i => f i*g i-h i*g i) by funext i;grind]
    exact i.sub j

def Singles (t : List A) (s : List (A→K)) (p : A→A→K) :=
  ∀ i∈t, Linear s (p i) ∧ p i i≠0 ∧ ∀ j∈t, j≠i → p i j=0

theorem singles {t : List A} {p : A→A→K} (nd : t.Nodup) (h : Singles t s p) :
    t.length ≤ s.length := by
  induction s generalizing t p with
  | nil =>
    cases t with
    | nil => exact Nat.le_refl _
    | cons i t =>
      obtain ⟨u,m,_⟩ := h i (by simp)
      exact (m (u.zero_nil i)).elim
  | cons z s ih =>
    have ex (i) : ∃ c:K, ∃ g:A→K, i∈t → Linear s g ∧ ∀ j, p i j = c*z j + g j := by
      by_cases hi : i∈t
      · obtain ⟨c,g,a,b⟩ := (h _ hi).1.pop
        exact ⟨c,g,fun _ => ⟨a,b⟩⟩
      · exact ⟨0,fun _ => 0,fun hi' => (hi hi').elim⟩
    let f (i) := (ex i).choose
    let g (i) := (ex i).choose_spec.choose
    have expr (i) (hi : i∈t) : Linear s (g i) ∧ ∀ j, p i j = f i*z j + g i j :=
      (ex i).choose_spec.choose_spec hi
    by_cases pivot : ∃ i∈t, f i ≠ 0
    · obtain ⟨i,m,no⟩ := pivot
      let b := Net.part t fun j => ¬j=i
      let d := fun j k => f i*g j k - f j*g i k
      have test : Singles b s d := by
        intro j hj
        obtain ⟨q,ne⟩ := Net.mem.mp hj
        have eq k : d j k = f i*p j k - f j*p i k := by
          rw [(expr j q).2,(expr i m).2];unfold d;grind
        refine ⟨((expr _ q).1.mul _).sub ((expr _ m).1.mul _),?_,?_⟩
        · rw [eq,(h _ m).2.2 j q ne]
          have := (h _ q).2.1
          grind
        · intro k hk nk
          obtain ⟨l,u⟩ := Net.mem.mp hk
          rw [eq,(h _ m).2.2 k l u,(h _ q).2.2 k l nk]
          grind
      have count := ih (Net.cell nd) test
      have d1 := Net.balance t (fun j => j=i)
      have cap : (Net.part t (fun j => j=i)).length ≤ [i].length :=
        (Net.cell nd).length_le_of_subset (fun _ h => List.mem_singleton.mpr (Net.mem.mp h).2)
      change b.length ≤ s.length at count
      change (Net.part t (fun j => j=i)).length + b.length = t.length at d1
      simp only [List.length_cons,List.length_nil] at cap ⊢; omega
    · have p' : Singles t s p := by
        intro i m
        refine ⟨?_,(h i m).2⟩
        have zero : f i = 0 := Classical.byContradiction fun n => pivot ⟨i,m,n⟩
        rw [show p i = g i by funext j;rw [(expr _ m).2,zero];grind]
        exact (expr _ m).1
      have := ih nd p'
      simp only [List.length_cons];omega


def tensorPow (s : List (A→K)) : Nat → List (A→K)
| 0 => [fun _ => 1]
| n+1 => tensor s (tensorPow s n)

theorem size (s : List (A→K)) (n : Nat) : (tensorPow s n).length = s.length^n := by
  induction n with
  | zero => simp [tensorPow]
  | succ n h => rw [tensorPow,tensor_len,h,Nat.pow_succ,Nat.mul_comm]

theorem linear_ext {z : A → I → K} {F : A → List I → K}
    (hz : ∀ i, Linear s (fun b => z b i))
    (hf : ∀ t, Linear r (fun b => F b t)) (t : List I) :
    Linear (tensor s r) (fun b => ext (z b) (F b) t) := by
  induction t generalizing F with
  | nil => simp only [ext];exact .zero
  | cons i t ih =>
    simp only [ext]
    exact ((hz i).prod (hf _)).sub (ih (F:=fun b t => F b (i::t)) fun t => hf _)

theorem linear_det (g : A → J → I → K) {l : List J}
    (hs : ∀ j∈l, ∀ i, Linear s (fun b => g b j i)) (t : List I) :
    Linear (tensorPow s l.length) (fun b => det (g b) l t) := by
  induction l generalizing t with
  | nil =>
    simp only [det,List.length_nil,tensorPow]
    by_cases ht : t=[]
    · simp only [ht,if_pos];exact .atom _ (by simp)
    · simp only [if_neg ht];exact .zero
  | cons j l ih =>
    rw [List.length_cons,tensorPow]
    exact linear_ext (I:=I) (z:=fun b => g b j) (F:=fun b => det (g b) l)
      (hs j (by simp)) (ih fun q m => hs q (by simp [m])) t

/-- A family of bilinear constraints with a nonsingular diagonal kernel and a
nonempty kernel at every off-diagonal pair. The bound counts all actual
points of the solution family, not just generic points. -/
theorem interpolate {g : A → A → J → I → K} {l : List J} {t : List A}
    (nd : l.Nodup) (nt : t.Nodup)
    (lin : ∀ a∈t, ∀ j∈l, ∀ i, Linear s (fun b => g a b j i))
    (diag : ∀ a∈t, Resolves l (g a a))
    (diff : ∀ a∈t, ∀ b∈t, b≠a → ∃ c:J→K,
      (∀ i, tot l (fun j => c j*g a b j i) = 0) ∧ ∃ j∈l, c j≠0) :
    t.length ≤ s.length^l.length := by
  have ex (a) : ∃ q, a∈t → det (g a a) l q ≠ 0 := by
    by_cases h : a∈t
    · obtain ⟨q,_,k⟩ := minor _ nd (diag _ h)
      exact ⟨q,fun _ => k⟩
    · exact ⟨[],fun m => (h m).elim⟩
  let q (a) := (ex a).choose
  let p := fun a b => det (g a b) l (q a)
  rw [← size]
  apply singles (p:=p) nt
  intro a m
  refine ⟨linear_det (g a) (lin _ m) _,(ex a).choose_spec m,?_⟩
  intro b h ne
  obtain ⟨c,u,v⟩ := diff a m b h ne
  exact zero_of _ c u v _

end
end Aperture101.Cofactor

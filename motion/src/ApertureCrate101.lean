import AperturePinned101
/- Polynomial values over a list of controls. No archimedean hypotheses. -/
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

variable {S : K→Prop} {l r : List K} {x y : K} {d e n : Nat}

def crate (d : Nat) : List K → List K
| [] => [1]
| z::l => times ((List.range (d+1)).map fun j => z^j) (crate d l)

theorem crate_length (l : List K) (d : Nat) : (crate d l).length=(d+1)^l.length := by
  induction l with
  | nil => simp [crate]
  | cons i l ih =>
    rw [crate,times_size,List.length_map,List.length_range,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm]

theorem crate_at {z : K} : x ∈ crate d (z::l) ↔
    ∃j≤d, ∃y∈crate d l, z^j*y=x := by
  simp only [crate,times,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨u,⟨j,t,rfl⟩,w,h,h'⟩
    exact ⟨j,by omega,w,h,h'⟩
  · rintro ⟨j,t,w,h,h'⟩
    exact ⟨z^j,⟨j,by omega,rfl⟩,w,h,h'⟩

theorem crate_one (l : List K) (d : Nat) : 1 ∈ crate d l := by
  induction l with
  | nil => simp [crate]
  | cons z l ih => exact crate_at.mpr ⟨0,by omega,1,ih,by rw [Semiring.pow_zero,Semiring.mul_one]⟩

theorem crate_mem (h : x∈l) : x ∈ crate 1 l := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl|w
    · exact crate_at.mpr ⟨1,by omega,1,crate_one _ _,by grind⟩
    · exact crate_at.mpr ⟨0,by omega,x,ih w,by rw [Semiring.pow_zero,Semiring.one_mul]⟩

theorem crate_mul {l : List K} (a : x ∈ crate d l) (b : y ∈ crate e l) :
    x*y ∈ crate (d+e) l := by
  induction l generalizing x y with
  | nil => simp [crate] at *;grind
  | cons z l ih =>
    obtain ⟨j,c,u,h,rfl⟩ := crate_at.mp a
    obtain ⟨k,f,v,i,rfl⟩ := crate_at.mp b
    refine crate_at.mpr ⟨j+k,by omega,u*v,ih h i,?_⟩
    rw [Semiring.pow_add];grind

theorem Span.extend (a : Span S l x) (h : l ⊆ r) : Span S r x := by
  induction a with
  | zero => exact .zero
  | use h' => exact .use (h h')
  | sub _ _ a b => exact .sub a b
  | smul e _ b => exact .smul e b

abbrev Digit (S : K→Prop) (l : List K) (d : Nat) := Span S (crate d l)

theorem Digit.mul (a : Digit S l d x) (b : Digit S l e y) : Digit S l (d+e) (x*y) := by
  refine (a.prod b).extend ?_
  intro z hz
  obtain ⟨u,hu,hv'⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
  exact crate_mul hu hv

theorem Digit.bump (a : Digit S l d x) (h : d ≤ e) : Digit S l e x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have q := Digit.mul a (.use (crate_one l k))
  rwa [Semiring.mul_one] at q

def Tin (S : K→Prop) (l : List K) (d : Nat) (x : K) :=
  ∃ a:K, a≠0 ∧ Digit S l d a ∧ Digit S l d (a*x)

theorem Tin.var (h : x ∈ l) : Tin S l 1 x :=
  ⟨1,by grind,.use (crate_one _ _),by rw [Semiring.one_mul];exact .use (crate_mem h)⟩

theorem Tin.sub (a : Tin S l d x) (b : Tin S l e y) : Tin S l (d+e) (x-y) := by
  obtain ⟨u,p,q,w⟩ := a
  obtain ⟨v,h,i,m⟩ := b
  refine ⟨u*v,by grind,Digit.mul q i,?_⟩
  rw [show u*v*(x-y)=u*x*v-u*(v*y) by grind]
  exact .sub (Digit.mul w i) (Digit.mul q m)

theorem Tin.add (a : Tin S l d x) (b : Tin S l e y) : Tin S l (d+e) (x+y) := by
  obtain ⟨u,p,q,w⟩ := a
  obtain ⟨v,h,i,m⟩ := b
  refine ⟨u*v,by grind,Digit.mul q i,?_⟩
  rw [show u*v*(x+y)=u*x*v+u*(v*y) by grind]
  exact (Digit.mul w i).add (Digit.mul q m)

theorem Tin.mul (a : Tin S l d x) (b : Tin S l e y) : Tin S l (d+e) (x*y) := by
  obtain ⟨u,p,q,w⟩ := a
  obtain ⟨v,h,i,m⟩ := b
  refine ⟨u*v,by grind,Digit.mul q i,?_⟩
  rw [show u*v*(x*y)=u*x*(v*y) by grind]
  exact Digit.mul w m

theorem Tin.inv (a : Tin S l d x) (h : x≠0) : Tin S l d x⁻¹ := by
  obtain ⟨u,p,q,w⟩ := a
  refine ⟨u*x,by grind,w,?_⟩
  rwa [Semiring.mul_assoc,Field.mul_inv_cancel h,Semiring.mul_one]

theorem Tin.bump (a : Tin S l d x) (h : d ≤ e) : Tin S l e x := by
  obtain ⟨u,p,q,w⟩ := a
  exact ⟨u,p,Digit.bump q h,Digit.bump w h⟩


theorem Tin.common (a : ∀ y∈r, Tin S l d y) :
    ∃ u:K, u≠0 ∧ Digit S l (r.length*d) u ∧ ∀ y∈r, Digit S l (r.length*d) (u*y) := by
  induction r with
  | nil => exact ⟨1,by grind,.use (crate_one _ _),by simp⟩
  | cons v r ih =>
    obtain ⟨u,p,q,w⟩ := ih (fun y hy => a y (List.mem_cons_of_mem _ hy))
    obtain ⟨b,h,i,m⟩ := a v (by simp)
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨u*b,by grind,Digit.mul q i,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|j
    · rw [Semiring.mul_assoc]; exact Digit.mul q m
    · rw [show u*b*y=u*y*b by grind]; exact Digit.mul (w y j) i

theorem Span.squeezed {u : K} (z : Span S r x) (h : ∀ y∈r, Digit S l d (u*y)) :
    Digit S l d (u*x) := by
  induction z with
  | zero => rw [Semiring.mul_zero];exact .zero
  | use p => exact h _ p
  | @sub v w _ _ q m =>
    rw [show u*(v-w)=u*v-u*w by grind];exact .sub q m
  | @smul v c i _ j =>
    rw [show u*(c*v)=c*(u*v) by grind];exact .smul i j

theorem digit_pow {u : K} (h : ∀ y∈r, Digit S l d (u*y))
    (a : x∈pow r n) : Digit S l (n*d) (u^n*x) := by
  induction n generalizing x with
  | zero =>
    rw [show x=1 by simpa [pow] using a,Semiring.pow_zero,Semiring.one_mul]
    exact .use (crate_one _ _)
  | succ n ih =>
    obtain ⟨v,hv,h'⟩ := List.mem_flatMap.mp a
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h'
    rw [Nat.succ_mul,Semiring.pow_succ,show u^n*u*(v*w)=u^n*w*(u*v) by grind]
    exact Digit.mul (ih hw) (h _ hv)

/-- A secant determinant tensor supported in n-fold products of horizontal
coordinates.  When they come from r.length bounded-degree rational
expressions in l.length controls, all powers fit one small box. -/
theorem Pack.compressed {X : Bi S} (B : Base S)
    (a : ∀ y∈r, Tin S l d y) (h : Pack S (pow r n) X) (diag : Bi.diag X ≠ 0) :
    ∃ v : List K, v.length=(n*(r.length*d)+1)^l.length ∧
      ∀ y, Equal X y → Span S v y := by
  obtain ⟨u,p,_,w⟩ := Tin.common a
  obtain ⟨f,bf,f0⟩ := X.lawful.projected B ⟨Map.id S,diag⟩
  have zero : u^n≠0 := by
    clear h
    induction n with
    | zero => rw [Semiring.pow_zero];grind
    | succ n ih => rw [Semiring.pow_succ];grind
  let z := u^n*(X.at' f)
  have nz : z≠0 := by unfold z;grind
  refine ⟨(crate (n*(r.length*d)) l).map (fun t => z⁻¹*t),?_,?_⟩
  · rw [List.length_map,crate_length]
  intro y eq
  have expr : X.at' (f.pull y) = y*(X.at' f) := by
    rw [←Bi.left_mul,←Bi.right_mul]
    exact congrArg (fun t => Bi.at' t f) eq
  have m := (h.basis (f.pull y) (fun _ => bf _)).squeezed (u:=u^n)
    (fun _ q => digit_pow w q)
  rw [expr,show u^n*(y*(X.at' f))=z*y by unfold z;grind] at m
  have v := m.shift z⁻¹
  rwa [←Semiring.mul_assoc z⁻¹,Field.inv_mul_cancel nz,Semiring.one_mul] at v

end
end Aperture101.Trace

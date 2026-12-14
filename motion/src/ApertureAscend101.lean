import ApertureEmbark101
/- Pins pass up exact fixed patterns, not directly to their real shadows. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}



theorem lift_dot (e : Quad V) (i : V) (w : Nat→V→K×K) :
    dot (normal (lift A x) (lift₂ A Z) i e) (lift₂ A w i) =
    mk A (fun n=>dot (normal (x n) (Z n) i e) (w n i)) := by
  by_cases h : i=e.a
  · simp only [dot,normal,weight,if_pos h];rfl
  by_cases j : i=e.b
  · simp only [dot,normal,weight,if_neg h,if_pos j];rfl
  by_cases z : i=e.c
  · simp only [dot,normal,weight,if_neg h,if_neg j,if_pos z];rfl
  simp only [dot,normal,weight,if_neg h,if_neg j,if_neg z];rfl

theorem lift_tot (l : List V) (e : Quad V) (w : Nat→V→K×K) :
    (tot l (fun i=>dot (normal (lift A x) (lift₂ A Z) i e) (lift₂ A w i))) =
    mk A (fun n=>tot l (fun i=>dot (normal (x n) (Z n) i e) (w n i))) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    rw [lift_dot,ih]
    rfl

theorem zero_row (e : Quad V) (h : e∉t) :
    ends s (pencil t) e=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i a
  exact h (Net.mem.mp (Net.mem.mp a).2).1

theorem zero_pair (w : Nat→I→K×K) (i:I) :
    lift₂ A w i = (0,0) ↔ A.p (fun n=>w n i=(0,0)) := by
  unfold lift₂
  constructor
  · intro e
    have a := (agree_iff A (fun n=>(w n i).1) (fun _=>0)).mp (congrArg Prod.fst e)
    have b := (agree_iff A (fun n=>(w n i).2) (fun _=>0)).mp (congrArg Prod.snd e)
    exact A.more (A.both a b) (fun _ h=>Prod.ext h.1 h.2)
  · intro h
    exact Prod.ext
      ((agree_iff A (fun n=>(w n i).1) (fun _=>0)).mpr
        (A.more h (fun _ j=>congrArg Prod.fst j)))
      ((agree_iff A (fun n=>(w n i).2) (fun _=>0)).mpr
        (A.more h (fun _ j=>congrArg Prod.snd j)))

theorem ascend (hp : A.p (fun n=>Pins s (pencil t) (normal (x n) (Z n)) F)) :
    Pins s (pencil t) (normal (lift A x) (lift₂ A Z)) F := by
  intro v
  let w : Nat→V→K×K := fun n i=>(rep A (v i).1 n,rep A (v i).2 n)
  have eq : lift₂ A w=v := by
    funext i
    exact Prod.ext (rep_eq A (v i).1) (rep_eq A (v i).2)
  rw [←eq]
  intro mov fix i hi
  have z := A.every F (fun n j=>w n j=(0,0))
    (fun j hj=>(zero_pair w j).mp (fix j hj))
  let trial := fun n e=>
    (tot (ends s (pencil t) e) (fun j=>dot (normal (x n) (Z n) j e) (w n j)))=0
  have m : A.p (fun n=>∀e∈t,trial n e) := by
    apply A.every t trial
    intro e _
    have h := mov e
    rw [lift_tot] at h
    exact (agree_iff A _ (fun _=>0)).mp h
  apply (zero_pair w i).mpr
  apply A.more (A.both hp (A.both m z))
  intro n g
  apply g.1 (w n) _ g.2.2 i hi
  intro e
  by_cases he : e∈t
  · exact g.2.1 e he
  rw [zero_row e he]
  rfl


end
end Aperture101.Germ

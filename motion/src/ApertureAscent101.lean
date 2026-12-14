import ApertureAscend101
/- Uniform algebraic pin bound in the germ. No degree-only passage to limits. -/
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


def tuples (s : List V) : Nat→List (List V)
  | 0 => [[]]
  | n+1 => []::s.flatMap (fun i=>(tuples s n).map (fun l=>i::l))

theorem all_tuples {m : Nat} (sub : F⊆s) (hn : F.length≤m) : F∈tuples s m := by
  induction m generalizing F with
  | zero =>
    have h : F=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h,tuples]
  | succ m ih =>
    cases F with
    | nil => simp [tuples]
    | cons i F =>
      rw [tuples]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨i,sub (by simp),List.mem_map_of_mem (ih ?_ ?_)⟩
      · exact fun _ h=>sub (List.mem_cons_of_mem i h)
      simp only [List.length_cons] at hn
      omega

theorem germ_anchored {x y : V→K} {Z : Quad V→K×K}
    (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sub : F⊆s) (pi : Pins s (pencil t) (normal x Z) F)
    (sep : ∀e∈t, x e.b-x e.a≠0) : Anchored s t x y Z F := by
  intro S B fix
  obtain ⟨U,u,b,p,k⟩ := pinned g sh sub pi B fix
  refine ⟨U,u,b,p,?_,k⟩
  intro e he
  have a : attends e e.a := by simp [attends]
  have c : attends e e.b := by simp [attends]
  obtain ⟨x₁,y₁⟩ := p _ (incident_mem g he a)
  obtain ⟨x₂,y₂⟩ := p _ (incident_mem g he c)
  have nz := sep e he
  have k₁ := sh e he e.a a
  have k₂ := sh e he e.b c
  have slope : U (Z e).1 := by
    have sym := u.mul (u.sub y₂ y₁) (u.inv (u.sub x₂ x₁) nz)
    rwa [show (y e.b-y e.a)*(x e.b-x e.a)⁻¹=(Z e).1 by grind] at sym
  have res := u.sub y₁ (u.mul slope x₁)
  rw [show y e.a-(Z e).1*x e.a=(Z e).2 by grind] at res
  exact ⟨slope,res⟩


def Photo (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K) (N : Nat) :=
  FrameGraph s t (point x y) ∧ Net.Shines t x y Z ∧
  (∀e∈t, x e.b - x e.a ≠ 0) ∧
  ∃F, F⊆s ∧ F.length≤N ∧ Pins s (pencil t) (normal x Z) F

variable {N : Nat}

theorem snap (hp : A.p (fun n=>Photo s t (x n) (y n) (Z n) N)) :
    Photo s t (lift A x) (lift A y) (lift₂ A Z) N := by
  refine ⟨scene (A.more hp (fun _ h=>h.1)),on_row (A.more hp (fun _ h=>h.2.1)),?_,?_⟩
  · intro e he
    exact (diff_iff A (fun n=>x n e.b-x n e.a) (fun _=>0)).mpr
      (A.more hp (fun _ h=>h.2.2.1 e he))
  have a : A.p (fun n=>∃F∈tuples s N,F⊆s ∧ F.length≤N ∧
      Pins s (pencil t) (normal (x n) (Z n)) F) := by
    apply A.more hp
    intro n h
    obtain ⟨F,sub,le,p⟩ := h.2.2.2
    exact ⟨F,all_tuples sub le,sub,le,p⟩
  obtain ⟨F,_,k⟩ := A.some (tuples s N) _ a
  obtain ⟨_,sub,le,_⟩ := Ultra.exists_at k
  exact ⟨F,sub,le,ascend (A.more k (fun _ h=>h.2.2))⟩

theorem rank {x y : V→K} {Z : Quad V→K×K} (h : Photo s t x y Z N) (S : K→Prop) :
    ∃b:List K,b.length≤2*N ∧ FiniteOver (Gen S b) (Gen S (Horizon.book s t x y Z)) := by
  obtain ⟨g,sh,sep,F,sub,le,p⟩ := h
  let b := Trace.controls F x y
  have fixed : ∀i∈F,Gen S b (x i) ∧ Gen S b (y i) :=
    fun i hi=>⟨Gen.has _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hi))),
      Gen.has _ (List.mem_append.mpr (.inr (List.mem_map_of_mem hi)))⟩
  obtain ⟨U,u,base,pt,row,c,_,span⟩ :=
    germ_anchored g sh sub p sep (Gen S b) (Gen.base S b) fixed
  refine ⟨b,?_,c,?_⟩
  · simp only [b,Trace.controls,List.length_append,List.length_map]
    omega
  intro z hz
  exact span _ (Gen.into u (fun _ a=>base _ (Gen.sub S b a))
    (Horizon.listed.mpr ⟨pt,row⟩) hz)


end
end Aperture101.Germ

import ApertureSmelt101
/- Uniform expression exhaustion of every fixed finite ordered list violating independence. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

def Fissure (S:K→Prop) (J:Nat→List K) (k:Nat) : List K → List K → Prop
  | _,[]=>False
  | s,x::l=>Rooted S J k s x ∨ Fissure S J k (x::s) l

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fissure.grow (h:Fissure S J k s l) (e:k≤m) : Fissure S J m s l:=by
  induction l generalizing s with
  | nil=>exact h
  | cons x l ih=>
    rcases h with a|b
    · exact .inl (a.grow e)
    · exact .inr (ih b)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gen_cons (S:K→Prop) (s:List K) (x:K) :
    Gen (Gen S s) [x]=Gen S (x::s):=by
  funext a
  apply propext
  constructor
  · intro h
    exact h _ (Gen.base _ _) (Gen.into (Gen.base _ _) (Gen.sub _ _)
      (fun y m=>Gen.has S (List.mem_cons_of_mem x m)))
      (fun z i=>Gen.has S (List.mem_cons.mpr (.inl (List.mem_singleton.mp i))))
  intro h
  exact h _ (Gen.base _ _) (fun _ z=>Gen.sub _ _ (Gen.sub _ _ z))
    (fun y m=>by
      rcases List.mem_cons.mp m with rfl|a
      · exact Gen.has _ (List.mem_singleton_self _)
      exact Gen.sub _ _ (Gen.has _ a))

theorem Fissure.bad (h:Fissure S J k s l) : ¬Free (Gen S s) l:=by
  induction l generalizing s with
  | nil=>exact False.elim h
  | cons x l ih=>
    intro g
    cases g with
    | cons a b=>
      rcases h with m|q
      · exact a m.dep
      · rw [gen_cons] at b;exact ih q b

theorem exists_fissure (cp:Supremum K) (g:Listed S J) (h:¬Free (Gen S s) l) :
    ∃k,Fissure S J k s l:=by
  induction l generalizing s with
  | nil=>exact (h .nil).elim
  | cons x l ih=>
    by_cases b:Dep (Gen S s) x
    · obtain ⟨k,c⟩:=exists_rooted cp g b
      exact ⟨k,.inl c⟩
    obtain ⟨k,u⟩:=ih (s:=x::s) (fun d=>h (.cons b (by rwa [gen_cons])))
    exact ⟨k,.inr u⟩

theorem remains_fissure (cp:Supremum K) (p:Pilots A L s)
    (v:∀ i,Follows A (fun n=>α n i) (θ i))
    (h:A.p (fun n=>Fissure S J k (L n) (roles.map (α n)))) :
    Fissure S J k s (roles.map θ):=by
  induction roles generalizing s L with
  | nil=>
    obtain ⟨_,q⟩:=Ultra.exists_at h
    exact q
  | cons i r ih=>
    simp only [List.map_cons,Fissure] at h ⊢
    rcases Ultra.either h with b|b
    · exact .inl (remains_rooted cp p (v i) b)
    · exact .inr (ih (p.cons (v i)) b)

def roster:List Role:=[.A,.B,.C,.D]

theorem all_names (i:Role) : i∈roster:=by cases i <;> simp [roster]

theorem uniform {I:Type} (l:List I) (P:Nat→I→Prop) (g:∀i,∀k m,k≤m→P k i→P m i)
    (h:∀i∈l,∃k,P k i) : ∃m,∀i∈l,P m i:=by
  induction l with
  | nil=>exact ⟨0,by simp⟩
  | cons i l ih=>
    obtain ⟨a,p⟩:=h i (by simp)
    obtain ⟨b,q⟩:=ih (fun j u=>h _ (List.mem_cons_of_mem i u))
    refine ⟨a+b,?_⟩
    intro j u
    rcases List.mem_cons.mp u with rfl|m
    · exact g _ _ _ (by omega) p
    · exact g _ _ _ (by omega) (q _ m)

end
end Aperture101.Dial

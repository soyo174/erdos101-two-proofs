import ApertureExcise101
/- Pull velocities back on the used names; no motion bound on any ambient labels. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E]


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : V→K} {Z : Quad V→K×K}
    {j : V→I} {r : I→V} {e : Quad V} {a : V}


theorem rename_normal (b : Back s j r) (g : FrameGraph s t (point x y)) (he : e∈t)
    (ha : a∈s) :
    normal (x ∘ r) (Z ∘ rowMap r) (j a) (rowMap j e) = normal x Z a e := by
  obtain ⟨m,n,p,q⟩ := g.g.vertices _ he
  have eq (i : V) (hi : i∈s) : j a = j i ↔ a=i :=
    ⟨fun h=>(b _ ha).symm.trans ((congrArg r h).trans (b _ hi)),congrArg j⟩
  unfold normal
  rw [Function.comp_apply,rowBack b g he]
  simp only [weight,rowMap,Function.comp_apply,eq _ m,eq _ n,eq _ p,
    b _ m,b _ n,b _ p,b _ q]

theorem rename_pins (b : Back s j r) (g : FrameGraph s t (point x y))
    (p : Pins s (pencil t) (normal x Z) F) :
    Pins (s.map j) (pencil (t.map (rowMap j))) (normal (x ∘ r) (Z ∘ rowMap r)) (F.map j) := by
  intro v mov fix i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  apply p (v ∘ j) _ (fun i he=>fix _ (List.mem_map_of_mem he)) _ ha
  intro e
  by_cases he : e∈t
  · obtain ⟨m,n,l,q⟩ := g.g.vertices _ he
    have h := mov (rowMap j e)
    rw [perm_tot (line_perm (rename_frame b g) (List.mem_map_of_mem he))] at h
    rw [perm_tot (line_perm g he)]
    simp only [tc,tn] at h ⊢
    change dot (normal (x ∘ r) (Z ∘ rowMap r) (j e.a) (rowMap j e)) (v (j e.a)) +
      (dot (normal (x ∘ r) (Z ∘ rowMap r) (j e.b) (rowMap j e)) (v (j e.b)) +
      (dot (normal (x ∘ r) (Z ∘ rowMap r) (j e.c) (rowMap j e)) (v (j e.c)) +
      (dot (normal (x ∘ r) (Z ∘ rowMap r) (j e.d) (rowMap j e)) (v (j e.d)) + 0)))=0 at h
    rw [rename_normal b g he m,rename_normal b g he n,rename_normal b g he l,
      rename_normal b g he q] at h
    exact h
  rw [zero_row e he]
  rfl

theorem rename_photo {N : Nat} (b : Back s j r) (h : Photo s t x y Z N) :
    Photo (s.map j) (t.map (rowMap j)) (x ∘ r) (y ∘ r) (Z ∘ rowMap r) N := by
  obtain ⟨g,sh,d,F,sub,len,p⟩ := h
  refine ⟨rename_frame b g,?_,?_,F.map j,?_,by simpa using len,rename_pins b g p⟩
  · intro f hf a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,k,rfl⟩ := hit (show attends (rowMap j e) a from ha)
    simp only [Function.comp_apply,b i (incident_mem g he k),rowBack b g he]
    exact sh e he i k
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨m,n,_⟩ := g.g.vertices _ he
    simp only [rowMap,Function.comp_apply,b _ m,b _ n]
    exact d e he
  intro i hi
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp hi
  exact List.mem_map_of_mem (sub h)


end
end Aperture101.Germ

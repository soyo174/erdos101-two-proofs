import ApertureAlgebra101
/- Relabel an actual finite configuration on its used names. -/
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


def rowMap (j : V→I) (e : Quad V) : Quad I :=
  ⟨j e.a,j e.b,j e.c,j e.d⟩

def Back (s : List V) (j : V→I) (r : I→V) := ∀i∈s,r (j i)=i

theorem after (m : attends e a) : attends (rowMap j e) (j a) := by
  unfold attends rowMap at *
  grind

theorem hit {z : I} (m : attends (rowMap j e) z) : ∃i,attends e i ∧ j i=z := by
  unfold attends rowMap at *
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨e.a,.inl rfl,rfl⟩
  · exact ⟨e.b,.inr (.inl rfl),rfl⟩
  · exact ⟨e.c,.inr (.inr (.inl rfl)),rfl⟩
  · exact ⟨e.d,.inr (.inr (.inr rfl)),rfl⟩

theorem rowBack (b : Back s j r) (g : FrameGraph s t (point x y)) (he : e∈t) :
    rowMap r (rowMap j e)=e := by
  obtain ⟨m,n,p,q⟩ := g.g.vertices _ he
  simp only [rowMap,b _ m,b _ n,b _ p,b _ q]

theorem mappedPair {p : V×V} (h : p∈CapAD101.edges e) :
    (j p.1,j p.2)∈CapAD101.edges (rowMap j e) := by
  change _ ∈ (CapAD101.edges e).map (fun q=>(j q.1,j q.2))
  exact List.mem_map_of_mem h

theorem rename_frame (b : Back s j r) (g : FrameGraph s t (point x y)) :
    FrameGraph (s.map j) (t.map (rowMap j)) (point (x ∘ r) (y ∘ r)) := by
  let X := point x y
  let Y := point (x ∘ r) (y ∘ r)
  have at_ (i : V) (hi : i∈s) : Y (j i)=X i := by
    funext z
    change X (r (j i)) z=X i z
    rw [b i hi]
  have inject (i : V) (hi : i∈s) (k : V) (hk : k∈s) (h : j i=j k) : i=k :=
    (b i hi).symm.trans ((congrArg r h).trans (b k hk))
  have inject₂ (e : Quad V) (m : e∈t) (f : Quad V) (n : f∈t)
      (h : rowMap j e=rowMap j f) : e=f :=
    (rowBack b g m).symm.trans ((congrArg (rowMap r) h).trans (rowBack b g n))
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,injective_map101 g.nv inject,injective_map101 g.nd inject₂,?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    change ∃z,Y (j v) z≠0
    rw [at_ _ hv]
    exact g.g.points.nz _ hv
  · intro i hi l hl ne
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
    change ∃p q,CapVal101.wedge (Y (j v)) (Y (j w)) p q≠0
    rw [at_ _ hv,at_ _ hw]
    exact g.g.points.distinct _ hv _ hw (fun h=>ne (congrArg j h))
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    have small (i : V) (h : i∈[e.a,e.b,e.c,e.d]) : i∈s :=
      incident_mem g he (by simpa [attends] using h)
    exact injective_map101 (f:=j) (g.g.properE _ he)
      (fun i hi k hk=>inject i (small i hi) k (small k hk))
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,k,l,w⟩ := g.g.vertices _ he
    exact ⟨List.mem_map_of_mem i,List.mem_map_of_mem k,List.mem_map_of_mem l,
      List.mem_map_of_mem w⟩
  · intro f hf a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,k,rfl⟩ := hit ha
    obtain ⟨m,n,_⟩ := g.g.vertices _ he
    change ∃p q,∀z,Y (j i) z=p*Y (j e.a) z+q*Y (j e.b) z
    rw [at_ _ (incident_mem g he k),at_ _ m,at_ _ n]
    exact g.col _ he _ k
  · intro f hf v hv p a c
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    have m := mappedPair (j:=r) a
    have n := mappedPair (j:=r) c
    rw [rowBack b g he] at m
    rw [rowBack b g hw] at n
    exact congrArg _ (g.uq e he w hw _ m n)
  · intro f hf v hv ne
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,n⟩ := g.apart e he w hw (fun h=>ne (congrArg _ h))
    obtain ⟨u,z,_⟩ := g.g.vertices _ hw
    refine ⟨j i,after hi,?_⟩
    change orient3 (Y (j i)) (Y (j w.a)) (Y (j w.b))≠0
    rw [at_ _ (incident_mem g he hi),at_ _ u,at_ _ z]
    exact n


end
end Aperture101.Germ

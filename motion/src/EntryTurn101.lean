import ApertureStamp101
import EntryGraphData101
namespace Aperture101
open Classical Array101 Array101.Down CapVal101 CapViewAD101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} {S U : List V} {E F : List (Quad V)} {x y : V → ℝ} {Y : V → XYZ → ℝ}

def roles : Row V (Quad V) := ⟨Quad.a,Quad.b,Quad.c,Quad.d⟩

theorem turn (β : ℝ) (g : FrameGraph U F Y) (h : Hereditary roles U F ℝ) :
    Redraw F.toFinset β 5 := by
  intro A sub n big _
  have ae : A.toList ⊆ F := fun _ he => List.mem_toFinset.mp (sub (Finset.mem_toList.mp he))
  have av : (vert A).toList ⊆ U := by
    intro i hi
    have m := Finset.mem_toList.mp hi
    simp only [vert,Finset.mem_union] at m
    rcases m with ((a|b)|c)|d
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp a
      exact (g.g.vertices e (List.mem_toFinset.mp (sub he))).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp b
      exact (g.g.vertices e (List.mem_toFinset.mp (sub he))).2.1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp c
      exact (g.g.vertices e (List.mem_toFinset.mp (sub he))).2.2.1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp d
      exact (g.g.vertices e (List.mem_toFinset.mp (sub he))).2.2.2
  obtain ⟨o,ho⟩ := big.nz
  obtain ⟨a,b,l,p,q,z,sep,sp,inc,sum,inj⟩ := h _ _ (Finset.nodup_toList _) av ae
    (by simpa using n) (fun e he => ends (Finset.mem_toList.mp he)) o (Finset.mem_toList.mpr ho)
  have gap (e) (he : e ∈ A) (f) (hf : f ∈ A) :
      a e.a + 1 ≤ a f.b ∧ a e.b + 1 ≤ a f.c ∧ a e.c + 1 ≤ a f.d :=
    sep _ (Finset.mem_toList.mpr he) _ (Finset.mem_toList.mpr hf)
  refine ⟨⟨a,b,l,fun _ he => inc _ (Finset.mem_toList.mpr he),?_,?_,?_,?_,
    ⟨p,q,z,fun _ he => sum _ (Finset.mem_toList.mpr he),
      fun _ he _ hf => inj _ (Finset.mem_toList.mpr he) _ (Finset.mem_toList.mpr hf)⟩⟩⟩
  · intro i hi j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hj
    linarith only [(gap e he f hf).1]
  · intro i hi j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hj
    linarith only [(gap e he f hf).2.1]
  · intro i hi j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hj
    linarith only [(gap e he f hf).2.2]
  · intro u
    obtain ⟨i,hi,off⟩ := sp u
    exact ⟨i,Finset.mem_toList.mp hi,off⟩

end
end Aperture101

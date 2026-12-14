import ApertureStandard101
/- Transfer only exact finite conditions. No claim that a primal limit
   is injective or avoids accidental collinearity. -/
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


theorem Ultra.some (A : Ultra) (l : List I) (f : Nat→I→Prop)
    (h : A.p (fun n=>∃i∈l,f n i)) : ∃i∈l,A.p (fun n=>f n i) := by
  apply Classical.byContradiction
  intro no
  have ans := A.every l (fun n i=>¬f n i) (fun i hi=>
    (A.side _).resolve_left (fun b=>no ⟨i,hi,b⟩))
  obtain ⟨n,⟨i,p,d⟩,all⟩ := Ultra.exists_at (A.both h ans)
  exact all i p d

omit [Field K] in
theorem Ultra.get (A : Ultra) (zero : K) (f : Nat→K→Prop)
    (h : A.p (fun n=>∃x,f n x)) : ∃x:Nat→K,A.p (fun n=>f n (x n)) := by
  let x := fun n=> if h : ∃u, f n u then Classical.choose h else zero
  refine ⟨x,A.more h ?_⟩
  intro n hn
  rw [show x n=Classical.choose hn from dif_pos hn]
  exact Classical.choose_spec hn

def lift (A : Ultra) (x : Nat→I→K) := fun i=>mk A (fun n=>x n i)
def lift₂ (A : Ultra) (Z : Nat→I→K×K) :=
  fun i=>(mk A (fun n=>(Z n i).1),mk A (fun n=>(Z n i).2))

theorem scene (h : A.p (fun n=>FrameGraph s t (point (x n) (y n)))) :
    FrameGraph s t (point (lift A x) (lift A y)) := by
  obtain ⟨q,g⟩ := Ultra.exists_at h
  let X := fun n=>point (x n) (y n)
  let Y := point (lift A x) (lift A y)
  have coord (a : V) (i : XYZ) : Y a i=mk A (fun n=>X n a i) := by
    unfold X Y point
    by_cases j : i=0
    · simp only [if_pos j];rfl
    by_cases k : i=1
    · simp only [if_neg j,if_pos k];rfl
    simp only [if_neg j,if_neg k];rfl
  refine ⟨⟨⟨fun _ _=>⟨2,by change (1:Cloud A K)≠0;grind⟩,?_⟩,g.g.properE,g.g.vertices⟩,
    ?_,g.nv,g.nd,g.uq,?_⟩
  · intro a ha b hb ne
    let l : List XYZ := [0,1,2]
    have full (i:XYZ) : i∈l := by unfold l XYZ at *;simp;omega
    have c : A.p (fun n=>∃i∈l,∃j∈l,CapVal101.wedge (X n a) (X n b) i j≠0) := by
      apply A.more h
      intro n v
      obtain ⟨i,j,e⟩ := v.g.points.distinct a ha b hb ne
      exact ⟨i,full i,j,full j,e⟩
    obtain ⟨i,_,e⟩ := A.some l _ c
    obtain ⟨j,_,e⟩ := A.some l _ e
    refine ⟨i,j,?_⟩
    change CapVal101.wedge (Y a) (Y b) i j≠0
    rw [CapVal101.wedge,coord,coord,coord,coord]
    exact (diff_iff A (fun n=>CapVal101.wedge (X n a) (X n b) i j) (fun _=>0)).mpr e
  · intro e he a ha
    let h₀ := fun n (r t : K)=>∀i,X n a i=r*X n e.a i+t*X n e.b i
    have w : A.p (fun n=>∃r t,h₀ n r t) := A.more h (fun _ j=>j.col _ he _ ha)
    obtain ⟨r,hr⟩ := A.get 0 (fun n r=>∃t,h₀ n r t) w
    obtain ⟨u,hu⟩ := A.get 0 (fun n t=>h₀ n (r n) t) hr
    refine ⟨mk A r,mk A u,?_⟩
    intro i
    change Y a i=mk A r*Y e.a i + mk A u*Y e.b i
    rw [coord,coord,coord]
    exact (agree_iff A (fun n=>X n a i)
      (fun n=>r n*X n e.a i+u n*X n e.b i)).mpr (A.more hu (fun _ w=>w i))
  · intro e he f hf ne
    let m := fun n a=>attends e a ∧ orient3 (X n a) (X n f.a) (X n f.b)≠0
    have c : A.p (fun n=>∃i∈s,m n i) := by
      apply A.more h
      intro n w
      obtain ⟨i,hi,k⟩ := w.apart e he f hf ne
      exact ⟨i,incident_mem w he hi,hi,k⟩
    obtain ⟨i,_,hi⟩ := A.some s m c
    obtain ⟨_,p,_⟩ := Ultra.exists_at hi
    exact ⟨i,p,(diff_iff A (fun n=>orient3 (X n i) (X n f.a) (X n f.b))
      (fun _=>0)).mpr (A.more hi (fun _ a=>a.2))⟩

theorem on_row (h : A.p (fun n=>Net.Shines t (x n) (y n) (Z n))) :
    Net.Shines t (lift A x) (lift A y) (lift₂ A Z) := by
  intro e he i hi
  exact (agree_iff A (fun n=>y n i)
    (fun n=>(Z n e).1 * x n i + (Z n e).2)).mpr (A.more h (fun _ g=>g _ he _ hi))

end
end Aperture101.Germ

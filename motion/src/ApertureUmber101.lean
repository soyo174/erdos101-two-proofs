import ApertureMoth101
/- Changing the names of a bounded physical patch does not alter incidence, gaps, or its moving equations. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

variable [LE K]

open Array101.Wave (Strong)
variable {σ τ:List V} {B C:List (Quad V)} {X₁ Y₁:V→K} {w₁:Quad V→K×K}

omit [Field K] [LE K] in
theorem renamed_pop {σ:List V} {p:V→I} {f:I→Prop} {g:V→Prop} (h:∀i∈σ,f (p i)=g i):
    CapAD101.pop (σ.map p) f=CapAD101.pop σ g:=by
  induction σ with
  | nil=>rfl
  | cons a l ih=>
    change CapAD101.tick (f (p a))+CapAD101.pop (l.map p) f=
      CapAD101.tick (g a)+CapAD101.pop l g
    rw [h _ (by simp),ih (fun i v=>h _ (by simp [v]))]

theorem renamed_raw (g:Raw σ B X₁ Y₁ w₁ R) {p:V→I} {q:I→V} (b:Back σ p q):
    Raw (σ.map p) (B.map (rowMap p)) (X₁∘q) (Y₁∘q) (w₁∘rowMap q) R:=by
  refine ⟨rename_frame b g.gr,?_,?_,?_,?_⟩
  · intro a ha c hc n
    obtain ⟨i,j,rfl⟩:=List.mem_map.mp ha
    obtain ⟨r,u,rfl⟩:=List.mem_map.mp hc
    apply Nat.le_trans _ (g.th i j r u (fun h=>n (congrArg p h)))
    apply Nat.le_of_eq
    apply renamed_pop
    intro v hv
    change (orient3 (point X₁ Y₁ (q (p v))) (point X₁ Y₁ (q (p i))) (point X₁ Y₁ (q (p r)))=0)=_
    rw [b _ hv,b _ j,b _ u]
  · intro f hf a ha
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hf
    obtain ⟨i,k,rfl⟩:=hit (show attends (rowMap p e) a from ha)
    simp only [Function.comp_apply,b i (incident_mem g.gr he k),rowBack b g.gr he]
    exact g.sh e he i k
  · intro e he f hf
    obtain ⟨c,u,rfl⟩:=List.mem_map.mp he
    obtain ⟨d,v,rfl⟩:=List.mem_map.mp hf
    obtain ⟨i,j,k,_⟩:=g.gr.g.vertices _ u
    obtain ⟨_,l,m,n⟩:=g.gr.g.vertices _ v
    simp only [Net.dots,rowMap,Function.comp_apply,b _ i,b _ j,b _ k,b _ l,b _ m,b _ n]
    exact g.gp c u d v
  intro i h
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
  simpa only [Function.comp_apply,b _ ha] using g.bx a ha

omit [LE K] in
theorem renamed_chart (g:FrameGraph σ B (point X₁ Y₁)) {p:V→I} {q:I→V}
    (b:Back σ p q) {f:ChartCoef K} (h:∀e∈B,Chart m X₁ Y₁ w₁ D f e):
    ∀e∈B.map (rowMap p),Chart m (X₁∘q) (Y₁∘q) (w₁∘rowMap q) D f e:=by
  intro e he
  obtain ⟨c,u,rfl⟩:=List.mem_map.mp he
  obtain ⟨i,j,k,_⟩:=g.g.vertices _ u
  simp only [Chart,row5,Function.comp_apply,rowBack b g u]
  change Binds m f (D (w₁ c).1) (D (w₁ c).2)
    [X₁ (q (p c.c)),X₁ (q (p c.b)),X₁ (q (p c.a)),(w₁ c).1,(w₁ c).2]
  rw [b _ k,b _ j,b _ i]
  exact h c u


def move (v:V) (σ τ:List V) (i:V):V:=readAt v τ (no σ i)

omit [Field K] [LE K] in
theorem shiftlist {v:V} (a:σ.map (no σ)=τ.map (no τ)):σ.map (move v σ τ)=τ:=by
  change σ.map (readAt v τ ∘ no σ)=τ
  rw [←List.map_map,a,List.map_map]
  exact (List.map_congr_left (g:=id) (fun i h=>Germ.back v τ i h)).trans (List.map_id _)

omit [LE K] in
theorem shiftrows {v:V} (u:FrameGraph τ C (point X₁ Y₁))
    (a:B.map (rowMap (no σ))=C.map (rowMap (no τ))):B.map (rowMap (move v σ τ))=C:=by
  change B.map (rowMap (readAt v τ) ∘ rowMap (no σ))=C
  rw [←List.map_map,a,List.map_map]
  exact (List.map_congr_left (g:=id) (fun i h=>rowBack (Germ.back v τ) u h)).trans (List.map_id _)

omit [Field K] [LE K] in
theorem inverse_move {v:V} (a:σ.map (no σ)=τ.map (no τ)):
    Back σ (move v σ τ) (move v τ σ):=by
  intro i u
  have b:no σ i∈τ.map (no τ):=a ▸ List.mem_map_of_mem u
  obtain ⟨j,h,e⟩:=List.mem_map.mp b
  unfold move
  rw [←e,Germ.back _ _ _ h,e,Germ.back _ _ _ u]

omit [LE K] in
theorem shifted {v:V} (u:FrameGraph τ C (point X₁ Y₁))
    {e f:Quad V} (h:f∈C) (a:rowMap (no σ) e=rowMap (no τ) f):
    rowMap (move v σ τ) e=f:=by
  change rowMap (readAt v τ) (rowMap (no σ) e)=f
  rw [a,rowBack (Germ.back v τ) u h]

end Pendulum

end
end Aperture101.Motion

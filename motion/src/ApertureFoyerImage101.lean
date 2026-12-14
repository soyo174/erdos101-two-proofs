import ApertureFoyerPivots101
import ApertureBeaconNames101
/- One fixed pattern carried by injections into a changing mother board. Off the child, the renaming need not be injective, surjective, or inverse to anything. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}

open Beacon (rename renamed)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Z₁:I→K} {W₁:Quad I→K×K} {u₀:I}

def Accurate (s:List V) (ρ:V→I):Prop:=∀i∈s,∀j∈s,ρ i=ρ j→i=j

theorem spread (a:Accurate s ρ) (z:V→K):
    ∃f:I→K,∀p∈s,f (ρ p)=z p:=by
  let test:=fun j:I=>∃p∈s,ρ p=j
  let f:=fun j:I=>if h:test j then z (Classical.choose h) else 0
  refine ⟨f,?_⟩
  intro p m
  have h:test (ρ p):=⟨_,m,rfl⟩
  obtain ⟨n,b⟩:=Classical.choose_spec h
  simp only [f,dif_pos h]
  exact congrArg z (a _ n _ m b)

theorem pull_scalar (b:t.map (rename ρ)⊆t₁)
    (h:Scalar t₁ X₁ Z₁):Scalar t (X₁ ∘ ρ) (Z₁ ∘ ρ):=by
  obtain ⟨u,v,g⟩:=h
  refine ⟨u ∘ rename ρ,v ∘ rename ρ,?_⟩
  intro e m i
  simpa only [renamed,Function.comp_apply] using g _ (b (List.mem_map_of_mem m)) i

theorem push_scalar (q:Seen s t) (h:Scalar t (X₁ ∘ ρ) Z)
    (p:∀i∈s,Z₁ (ρ i)=Z i):
    Scalar (t.map (rename ρ)) X₁ Z₁:=by
  obtain ⟨u,v,g⟩:=h
  have l (e:Quad I):∃r:K×K,e∈t.map (rename ρ)→
    ∀j:Role,Z₁ (name j e)=r.1*X₁ (name j e)+r.2:=by
    by_cases y:e∈t.map (rename ρ)
    · obtain ⟨f,i,rfl⟩:=List.mem_map.mp y
      refine ⟨(u f,v f),?_⟩
      intro _ j
      simp only [renamed,p _ (q _ i j)]
      exact g _ i j
    exact ⟨(0,0),fun z=>(y z).elim⟩
  exact ⟨fun e=>(l e).choose.1,fun e=>(l e).choose.2,fun e m=>(l e).choose_spec m⟩

theorem on_image (q:Seen s t) (a:Accurate s ρ)
    (f:Full t (X₁ ∘ ρ) (Y₁ ∘ ρ) (W₁ ∘ rename ρ)):
    Full (t.map (rename ρ)) X₁ Y₁ W₁:=by
  rintro r ⟨u,h⟩
  let r₀:Mode V K:=⟨r.u ∘ ρ,r.v ∘ ρ⟩
  have w:Fits t (X₁ ∘ ρ) (W₁ ∘ rename ρ) r₀:=by
    refine ⟨u ∘ rename ρ,?_⟩
    intro e m i
    simpa only [r₀,renamed,Function.comp_apply] using h _ (List.mem_map_of_mem m) i
  obtain ⟨z,j,k,l⟩:=f r₀ w
  obtain ⟨Z,p⟩:=spread a z
  refine ⟨Z,push_scalar q j p,push_scalar q k ?_,push_scalar q l ?_⟩ <;>
    intro i m <;> simp only [r₀,p i m,Function.comp_apply]

theorem image_key (j:Key (Scalar t (X₁ ∘ ρ)) s F):
    Key (Scalar (t.map (rename ρ)) X₁) (s.map ρ) (F.map ρ):=by
  intro z h v i m
  obtain ⟨p,a,rfl⟩:=List.mem_map.mp m
  exact j _ (pull_scalar (List.Subset.refl _) h)
    (fun _ l=>v _ (List.mem_map_of_mem l)) _ a


theorem Accurate.nodup (j:Accurate s ρ) (u:F⊆s) (h:F.Nodup):(F.map ρ).Nodup:=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun a b n e=>n (j _ (u a) _ (u b) e)) h)

theorem image_rank :
    depth (s.map ρ) (t.map (rename ρ)) X₁ ≤ depth s t (X₁ ∘ ρ):=by
  have a:=short (image_key (ρ:=ρ) (pins s t (X₁ ∘ ρ)))
  rw [List.length_map] at a
  exact a

section
variable [LE K]
theorem chart_pull (j:Seen s t) (h:Raw (s.map ρ) (t.map (rename ρ)) X₁ Y₁ W₁ R):
    Ridge.Hull.Chart s t (X₁ ∘ ρ) (Y₁ ∘ ρ) (W₁ ∘ rename ρ):=by
  refine ⟨j,?_,?_⟩
  · intro e m f n
    exact h.gp _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n)
  intro e m i hi
  refine h.sh (rename ρ e) (List.mem_map_of_mem m) (ρ i) ?_
  rcases hi with rfl|rfl|rfl|rfl <;> simp [CapBall101.convert,CapRoles101.Quad.Uses,rename]
end
end Foyer
end
end Aperture101.Motion

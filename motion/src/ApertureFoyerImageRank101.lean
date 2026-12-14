import ApertureFoyerDiagonal101
/- Rank is invariant under a partial reindexing. A cheapest determining set need not be supported on the observed labels. -/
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


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem image_equal (a:Accurate s ρ) (q:Seen s t):
    depth (s.map ρ) (t.map (rename ρ)) X₁=depth s t (X₁ ∘ ρ):=by
  apply Nat.le_antisymm image_rank
  let L:=hub (s.map ρ) (t.map (rename ρ)) X₁
  have pick (G:List I):∃F:List V,F.length≤G.length ∧ ∀i∈s,ρ i∈G→i∈F:=by
    induction G with
    | nil=>exact ⟨[],Nat.le_refl _,fun _ _ h=>by contradiction⟩
    | cons p ps ih=>
      obtain ⟨F,b,c⟩:=ih
      by_cases h:∃i∈s,ρ i=p
      · obtain ⟨i,v,rfl⟩:=h
        refine ⟨i::F,by simp;omega,?_⟩
        intro j b w
        rcases List.mem_cons.mp w with j₁|j₂
        · exact List.mem_cons.mpr (.inl (a _ b _ v j₁))
        exact List.mem_cons.mpr (.inr (c _ b j₂))
      refine ⟨F,by simp;omega,?_⟩
      intro j b w
      exact c _ b ((List.mem_cons.mp w).resolve_left (fun z=>h ⟨_,b,z⟩))
  obtain ⟨F,b,c⟩:=pick L
  apply Nat.le_trans _ b
  apply short
  intro z h g i l
  let f:=fun j:I=>if h:∃p∈s,ρ p=j then z (Classical.choose h) else 0
  have eq (p:V) (m:p∈s):f (ρ p)=z p:=by
    have h:∃i∈s,ρ i=ρ p:=⟨_,m,rfl⟩
    obtain ⟨n,b⟩:=Classical.choose_spec h
    simp only [f,dif_pos h]
    exact congrArg z (a _ n _ m b)
  rw [←eq _ l]
  refine pins _ _ _ f (push_scalar q h eq) ?_ _ (List.mem_map_of_mem l)
  intro p m
  by_cases d:∃i∈s,ρ i=p
  · obtain ⟨j,u,rfl⟩:=d
    exact (eq j u).trans (g _ (c _ u m))
  simp only [f,dif_neg d]

end Foyer
end
end Aperture101.Motion

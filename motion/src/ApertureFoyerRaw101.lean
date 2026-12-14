import ApertureFoyerRift101
/- Pull a true table back to an arbitrary accurately indexed finite pattern. No ambient bijection or inhabitant is needed. -/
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

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

theorem unmap {f:V→V} (h:∀p∈s,f p=p):s.map f=s:=by
  have w:s.map f=s.map id:=List.map_congr_left h
  simpa only [List.map_id] using w

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raw (p:Accurate s ρ) (q:Seen s t)
    (w:Raw (s.map ρ) (t.map (rename ρ)) X₁ Y₁ W₁ R):
    Raw s t (X₁∘ρ) (Y₁∘ρ) (W₁∘rename ρ) R:=by
  by_cases g:Nonempty V
  · let u:=fun i:I=>if h:∃a∈s,ρ a=i then Classical.choose h else Classical.choice g
    have b (a:V) (l:a∈s):u (ρ a)=a:=by
      have e:∃j∈s,ρ j=ρ a:=⟨_,l,rfl⟩
      obtain ⟨k,v⟩:=Classical.choose_spec e
      simp only [u,dif_pos e]
      exact p _ k _ l v
    have c:Back (s.map ρ) u ρ:=by
      intro i n
      obtain ⟨a,m,rfl⟩:=List.mem_map.mp n
      rw [b _ m]
    have l:=Pendulum.renamed_raw w c
    have r:(s.map ρ).map u=s:=by
      rw [List.map_map]
      exact unmap b
    have a:(t.map (rename ρ)).map (rowMap u)=t:=by
      rw [List.map_map]
      apply unmap
      intro e m
      have h (o:Role):u (ρ (name o e))=name o e:=b _ (q _ m o)
      have a:=h .A
      have c:=h .B
      have d:=h .C
      have f:=h .D
      simp only [name] at a c d f
      simp only [Function.comp_apply,rowMap,rename,a,c,d,f]
    rw [r,a] at l
    exact l
  have emp:s=[]:=by cases s with | nil=>rfl | cons x _=>exact (g ⟨x⟩).elim
  have none:t=[]:=by cases t with | nil=>rfl | cons e _=>exact (g ⟨e.a⟩).elim
  subst s t
  refine ⟨⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,List.nodup_nil,List.nodup_nil,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    intro x h <;> exact (List.not_mem_nil h).elim

end Foyer
end
end Aperture101.Motion

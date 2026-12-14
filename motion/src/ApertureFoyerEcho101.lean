import ApertureFoyerEqual101
/- Exact mother columns directly determine every sufficiently deep child on which they pass one inverse test. No second chart freezing is required for this step. -/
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

variable {η:K}

theorem cluster (j:Seen s₀ t₀) (i:s⊆s₀) (b:depth s₀ t₀ X≤m)
    (v:∀j,Scalar t₀ X (fun i=>M i j)) (hp:0<η)
    (w:∀a:Fin m→K,(∀i∈s,Box η (dot (M i) a))→∀j,Box 1 (a j)):
    Key (Scalar t₀ X) s₀ s ∧ depth s₀ t₀ X=m ∧ ∀f,Scalar t₀ X f→Table s₀ M f:=by
  have f₀:∀a:Fin m→K,(∀i∈s₀,Box η (dot (M i) a))→∀j,Box 1 (a j):=
    fun a h=>w a (fun x y=>h x (i y))
  have d:=test_lower hp v f₀
  have col (k:Fin m):Table s₀ M (fun i=>M i k):=by
    refine ⟨Array101.Harp.unit k,?_⟩
    intro i _
    have l:Linear (fun a:Fin m→K=>a k):=fun _ _ _=>rfl
    have u:(fun j=>Array101.Harp.unit (K:=K) j k)= Array101.Harp.unit k:=by
      funext y
      simp only [Array101.Harp.unit]
      by_cases y=k <;> grind
    have e:=l.dot_units (M i)
    rw [u] at e
    exact e.trans (by
      unfold dot
      apply congrArg (Variation.tot (List.finRange m))
      funext a
      grind)
  have e:=Enough.family (Table.space s₀ M) (Table.zero _ _) col (test_indep hp f₀)
  have e':Enough s₀ (Table s₀ M) (depth s₀ t₀ X):=fun G h=>Nat.le_trans b (e G h)
  have span (f:V→K) (h:Scalar t₀ X f):Table s₀ M f:=by
    obtain ⟨g,⟨a,l⟩,z⟩:=e'.column (Table.space _ _) (Table.zero _ _)
      (fun _ m=>m.scalar j v) h
    exact ⟨a,fun x y=>(z x y).symm.trans (l x y)⟩
  refine ⟨?_,Nat.le_antisymm b d,span⟩
  intro f h r
  obtain ⟨a,l⟩:=span _ h
  have z:=test_indep hp w a (fun i₀ m=>(l _ (i m)).symm.trans (r _ m))
  intro p m
  rw [l _ m,show a=(fun _=>0) from funext z]
  exact (dot_linear _).zero

theorem echo (j:Seen s₀ t₀) (i:s⊆s₀) (k:t⊆t₀) (b:depth s₀ t₀ X≤m) (h:depth s t X≤m)
    (v:∀j,Scalar t₀ X (fun i=>M i j)) (hp:0<η)
    (w:∀a:Fin m→K,(∀i∈s,Box η (dot (M i) a))→∀j,Box 1 (a j)):
    Echoes s₀ t₀ s t X:=by
  obtain ⟨key,d,_⟩:=cluster j i b v hp w
  exact attach k key (d.symm ▸ h)

end Foyer
end
end Aperture101.Motion

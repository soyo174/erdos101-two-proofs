import ApertureHullFix101
import ChimeRank101
/- Fixed-template rank and the exact extension of scalar columns. Only horizontal coordinates enter the comparison with the mother. -/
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

theorem push_key (k:Key (Scalar t X) s F) (h:Ridge.Hull.Cross s t X X' J)
    (nz:∀i∈s,J i≠0):Key (Scalar t X') s F:=by
  intro z g u i m
  have e:=k _ ((h z).mp g) (fun j b=>by simp [Ridge.Hull.times,u j b,Semiring.mul_zero]) _ m
  unfold Ridge.Hull.times at e
  have n:=nz i m
  grind

theorem pull_key (k:Key (Scalar t X') s F) (h:Ridge.Hull.Cross s t X X' J)
    (seen:Seen s t) (nz:∀i∈s,J i≠0):Key (Scalar t X) s F:=by
  rintro z ⟨a,b,g⟩ u i m
  let f:=fun j=>(J j)⁻¹*z j
  have eq:∀j∈s,Ridge.Hull.times J f j=z j:=by
    intro j v
    unfold Ridge.Hull.times f
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (nz j v),Semiring.one_mul]
  have a₁:Scalar t X' f:=(h _).mpr ⟨a,b,fun e v l=>
    (eq _ (seen _ v l)).trans (g e v l)⟩
  have a₂:=k _ a₁ (fun j l=>by simp [f,u j l,Semiring.mul_zero]) _ m
  rw [←eq _ m,Ridge.Hull.times,a₂,Semiring.mul_zero]

theorem rank (h:Ridge.Hull.Cross s t X X' J) (seen:Seen s t) (nz:∀i∈s,J i≠0):
    depth s t X'=depth s t X:=
  Nat.le_antisymm (short (push_key (pins _ _ _) h nz))
    (short (pull_key (pins _ _ _) h seen nz))

theorem attach (a:t⊆t₀) (j:Key (Scalar t₀ X) s₀ s)
    (e:depth s t X≤depth s₀ t₀ X):Echoes s₀ t₀ s t X:=by
  refine ⟨j,?_⟩
  intro z hz
  apply Classical.byContradiction
  intro no
  have u (f:V→K) (hf:Scalar t₀ X f) (c:K)
      (h:Dark (hub s t X) (fun i=>f i-c*z i)):c=0:=by
    apply Classical.byContradiction
    intro nz
    apply no
    refine ⟨_,(Array101.Harp.scalar t₀ X).mul hf c⁻¹,?_⟩
    obtain ⟨u,v,w⟩:=hf
    have p:Scalar t X f:=⟨u,v,fun _ i=>w _ (a i)⟩
    have q:=pins s t X _ ((Array101.Harp.scalar t X).erase p hz c) h
    intro i hi
    have k:=q _ hi
    simp only at k ⊢
    grind
  have zero:Scalar t₀ X (fun _=>0):=⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩
  obtain ⟨G,g,m⟩:=exchange z (Array101.Harp.scalar t₀ X) zero u
  have k:Key (Scalar t₀ X) s₀ G:=by
    intro f h v
    have r:=m f h v
    obtain ⟨b,c,w⟩:=h
    exact j _ ⟨b,c,w⟩ (pins s t X _ ⟨b,c,fun _ i=>w _ (a i)⟩ r)
  have sm:=short k
  unfold depth at *
  omega

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem freeze (cp:Supremum K) (q:Ridge.Hull.Chart s t X Y W) (g:Full t X Y W):
    ∃δ:K,0<δ ∧ ∀{X' Y':V→K}{W':Quad V→K×K},
      Ridge.Hull.Chart s t X' Y' W'→Size s (move X Y X' Y') δ→
      Full t X' Y' W' ∧ depth s t X'=depth s t X ∧
      ∀F:List V,Key (Scalar t X') s F ↔ Key (Scalar t X) s F:=by
  obtain ⟨δ,p,h⟩:=Ridge.Hull.fix cp q g
  refine ⟨δ,p,?_⟩
  intro X' Y' W' q' m
  obtain ⟨f,A,B,J,_,_,_,a,r⟩:=h _ _ _ q' m
  have nz:∀i∈s,1-J i≠0:=by
    intro i v
    have u:=(r i v).1
    unfold rad at u
    split at u <;> grind
  exact ⟨f,rank a q.1 nz,fun _=>⟨fun b=>pull_key b a q.1 nz,fun b=>push_key b a nz⟩⟩
end Foyer
end
end Aperture101.Motion

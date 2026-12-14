import ApertureFoyerTest101
/- At any fixed pair of accuracies, one and the same index has the required chart and pivot values. No genuine realization of the limit chart is presupposed. -/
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
open Aperture101.Burst.Meter (Gauge)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {P:(V→K)→Prop} {G:List V} {f g:V→K}
variable {A:Ultra} {ss:Nat→List I} {tt:Nat→List (Quad I)} {ρρ:Nat→V→I}
  {XX YY YY₀:Nat→I→K} {WW WW₀:Nat→Quad I→K×K} {rR dd:Nat→K}

open Array101.Harp (Linear dot dot_linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ZZ:Nat→I→Fin m→K} {C:K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Enough.mono (a:Enough s P m) (j:k≤m):Enough s P k:=
  fun G h=>Nat.le_trans j (a G h)

theorem Proto.depth_le (q:Enough s (Proto A s ρρ tt XX) m)
    (u:Reads A s (fun n=>XX n ∘ ρρ n) X) (c:Ridge.Hull.Chart s t X Y W)
    (sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n)):m≤depth s t X:=
  q (hub s t X) (fun _ h=>pins s t X _ (h.scalar u c sub))

theorem come {ε:K} (q:Enough s (Proto A s ρρ tt XX) (depth s t X))
    (u:Reads A s (fun n=>XX n ∘ ρρ n) X) (v:Reads A s (fun n=>YY n ∘ ρρ n) Y)
    (c:Ridge.Hull.Chart s t X Y W) (sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n))
    (dp:0<δ) (ep:0<ε):
    A.p (fun n=>Size s (move X Y (XX n ∘ ρρ n) (YY n ∘ ρρ n)) δ ∧
      Spike (Scalar (tt n) (XX n)) ((hub s t X).map (ρρ n)) ε):=by
  apply A.both _ (Proto.units q u c sub ep)
  exact A.every s (fun n i=>Box δ (XX n (ρρ n i)-X i) ∧ Box δ (YY n (ρρ n i)-Y i))
    (fun i h=>A.both (u i h _ dp) (v i h _ dp))

theorem restore (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (f:Full t X Y W)
    (u:Reads A s (fun n=>XX n ∘ ρρ n) X) (v:Reads A s (fun n=>YY n ∘ ρρ n) Y)
    (b:A.p (fun n=>Sample s t (ρρ n) (ss n) (tt n) (XX n) (YY n) (YY₀ n)
      (WW n) (WW₀ n) (rR n) (dd n) m))
    (p:∀ε:K,0<ε→A.p (fun n=>Robust s (ρρ n) (tt n) (XX n) (ZZ n) R C ε))
    (h:depth s t X≤m):
    depth s t X=m ∧
      A.p (fun n=>Returned s t (ρρ n) (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) m):=by
  have sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n):=A.more b (fun _ l=>l.2.2.2.1)
  have q:=Proto.test cp p
  have eq:=Nat.le_antisymm h (Proto.depth_le q u c sub)
  refine ⟨eq,?_⟩
  rw [←eq] at b ⊢
  exact transfer cp c f u v b (q.mono h)

end Foyer
end
end Aperture101.Motion

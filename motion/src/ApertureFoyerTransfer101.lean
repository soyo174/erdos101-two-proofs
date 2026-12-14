import ApertureFoyerEnough101
/- Limit of actual mother columns at a fixed reindexed pattern. Only normalized x and y must converge; no slope, scaling factor or ambient size limit is needed. -/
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

def Sample (s:List V) (t:List (Quad V)) (ρ:V→I)
    (s₁:List I) (t₁:List (Quad I)) (X₁ Y₁ Y₀:I→K) (W₁ W₀:Quad I→K×K)
    (R d:K) (h:Nat):Prop:=
  Accurate s ρ ∧ Gauge (s.map ρ) (t.map (rename ρ)) X₁ Y₀ W₀ R d Y₁ W₁ ∧
  s.map ρ⊆s₁ ∧ t.map (rename ρ)⊆t₁ ∧ depth s₁ t₁ X₁≤h

def Returned (s:List V) (t:List (Quad V)) (ρ:V→I) (s₁:List I) (t₁:List (Quad I))
    (X₁ Y₀:I→K) (W₀:Quad I→K×K) (h:Nat):Prop:=
  Full (t.map (rename ρ)) X₁ Y₀ W₀ ∧ Echoes s₁ t₁ (s.map ρ) (t.map (rename ρ)) X₁ ∧
  depth s₁ t₁ X₁=h

theorem transfer (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (f:Full t X Y W)
    (u:Reads A s (fun n=>XX n ∘ ρρ n) X) (v:Reads A s (fun n=>YY n ∘ ρρ n) Y)
    (b:A.p (fun n=>Sample s t (ρρ n) (ss n) (tt n) (XX n) (YY n) (YY₀ n)
      (WW n) (WW₀ n) (rR n) (dd n) (depth s t X)))
    (q:Enough s (Proto A s ρρ tt XX) (depth s t X)):
    A.p (fun n=>Returned s t (ρρ n) (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) (depth s t X)):=by
  obtain ⟨δ,ε,p,w,r⟩:=land cp c f
  have sub:=A.more b (Q:=fun n=>t.map (rename (ρρ n))⊆tt n) (fun _ h=>h.2.2.2.1)
  have z:=Proto.units q u c sub w
  have k:A.p (fun n=>Size s (move X Y (XX n ∘ ρρ n) (YY n ∘ ρρ n)) δ):=
    A.every s (fun n i=>Box δ (XX n (ρρ n i)-X i) ∧ Box δ (YY n (ρρ n i)-Y i))
      (fun i m=>A.both (u _ m _ p) (v _ m _ p))
  apply A.more (A.both b (A.both k z))
  rintro n ⟨⟨a,g,i,j,m⟩,h,o⟩
  exact r a g h i j o m

end Foyer
end
end Aperture101.Motion

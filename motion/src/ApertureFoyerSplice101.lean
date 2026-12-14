import ApertureFoyerImage101
/- Reinsert a frozen finite pattern as an arbitrary injected child and undo the vertical normalization. The mother can use an entirely different label type. -/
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

theorem visit (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (f:Full t X Y W):
    ∃δ:K,0<δ ∧ ∀{I:Type}{ρ:V→I}{X₁ Y₁ Y₀:I→K}{W₁ W₀:Quad I→K×K}{R d:K},
      Accurate s ρ→Gauge (s.map ρ) (t.map (rename ρ)) X₁ Y₀ W₀ R d Y₁ W₁→
      Size s (move X Y (X₁ ∘ ρ) (Y₁ ∘ ρ)) δ→
      Full (t.map (rename ρ)) X₁ Y₀ W₀ ∧
      ∀{s₁:List I}{t₁:List (Quad I)},t.map (rename ρ)⊆t₁→
      Key (Scalar t₁ X₁) s₁ (s.map ρ)→depth s t X≤depth s₁ t₁ X₁→
      Echoes s₁ t₁ (s.map ρ) (t.map (rename ρ)) X₁:=by
  obtain ⟨δ,p,h⟩:=freeze cp c f
  refine ⟨δ,p,?_⟩
  intro I ρ X₁ Y₁ Y₀ W₁ W₀ R d a g k
  obtain ⟨j,q,_⟩:=h (chart_pull c.1 g.raw) k
  refine ⟨(gauge g).mpr (on_image c.1 a j),?_⟩
  exact fun v n y=>attach v n (Nat.le_trans image_rank (by rw [q];exact y))

theorem land (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (f:Full t X Y W):
    ∃δ ε:K,0<δ ∧ 0<ε ∧
    ∀{I:Type}{ρ:V→I}{X₁ Y₁ Y₀:I→K}{W₁ W₀:Quad I→K×K}{R d:K},
      Accurate s ρ→Gauge (s.map ρ) (t.map (rename ρ)) X₁ Y₀ W₀ R d Y₁ W₁→
      Size s (move X Y (X₁ ∘ ρ) (Y₁ ∘ ρ)) δ→
      ∀{s₁:List I}{t₁:List (Quad I)},s.map ρ⊆s₁→t.map (rename ρ)⊆t₁→
      Spike (Scalar t₁ X₁) ((hub s t X).map ρ) ε→depth s₁ t₁ X₁≤depth s t X→
      Full (t.map (rename ρ)) X₁ Y₀ W₀ ∧
      Echoes s₁ t₁ (s.map ρ) (t.map (rename ρ)) X₁ ∧ depth s₁ t₁ X₁=depth s t X:=by
  obtain ⟨δ,p,h⟩:=visit cp c f
  obtain ⟨ε,w,g⟩:=stable K (depth s t X)
  refine ⟨δ,ε,p,w,?_⟩
  intro I ρ X₁ Y₁ Y₀ W₁ W₀ R d a r k s₁ t₁ i j v m
  obtain ⟨q,z⟩:=h a r k
  have nod:=a.nodup (hub_sub (X:=X) c.1) (hub_nd c.1)
  have sub:=List.map_subset ρ (hub_sub (X:=X) c.1)
  obtain ⟨x,y⟩:=g (List.length_map ρ) nod (sub.trans i)
    (Array101.Harp.scalar t₁ X₁) v (pins s₁ t₁ X₁)
  have key:Key (Scalar t₁ X₁) s₁ (s.map ρ):=
    fun f b u=>y m _ b (fun _ l=>u _ (sub l))
  exact ⟨q,z j key x,Nat.le_antisymm m x⟩

end Foyer
end
end Aperture101.Motion

import ApertureFoyerRank101
import PaletteBridge101
/- Transport through an arbitrary affine change of vertical scale and slope, including the actual rank-cell gauge. -/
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

open Aperture101.Burst.Meter (Gauge)
theorem transport (nz:d₀≠0)
    (v:∀e∈t,∀i:Role,Y (name i e)=d₀*Y' (name i e)+a*X (name i e)+b)
    (h:∀e∈t,(W e).1=d₀*(W' e).1+a)
    (f:Full t X Y' W'):Full t X Y W:=by
  rintro r ⟨S,p⟩
  let q:Mode V K:=⟨r.u,fun i=>d₀⁻¹*(r.v i-a*r.u i)⟩
  have l:=Field.inv_mul_cancel nz
  have fit:Fits t X W' q:=by
    refine ⟨fun e=>(d₀⁻¹*(S e).1,d₀⁻¹*(S e).2),?_⟩
    intro e m i
    have j:=h e m
    have z:=p e m i
    simp only [q]
    grind only
  obtain ⟨Z,sa,sb,sc⟩:=f q fit
  refine ⟨Z,sa,sb,?_⟩
  obtain ⟨A,B,k⟩:=sa
  obtain ⟨C,D,u⟩:=sb
  obtain ⟨F,G,w⟩:=sc
  refine ⟨fun e=>d₀*F e+a*C e-b*A e,fun e=>d₀*G e+a*D e-b*B e,?_⟩
  intro e m i
  have j:=v e m i
  have c:=u e m i
  have d:=w e m i
  have g:=k e m i
  simp only [q] at c d
  grind only

theorem transport_iff (nz:d₀≠0)
    (v:∀e∈t,∀i:Role,Y (name i e)=d₀*Y' (name i e)+a*X (name i e)+b)
    (h:∀e∈t,(W e).1=d₀*(W' e).1+a):
    Full t X Y W ↔ Full t X Y' W':=by
  refine ⟨?_,transport nz v h⟩
  have j:=Field.inv_mul_cancel nz
  apply transport (a:= -(d₀⁻¹*a)) (b:= -(d₀⁻¹*b)) (d₀:=d₀⁻¹)
  · grind only
  · intro e m i;have:=v e m i;grind only
  · intro e m;have:=h e m;grind only
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem raw_chart (q:Raw s t X Y W R):Ridge.Hull.Chart s t X Y W:=by
  refine ⟨?_,q.gp,q.sh⟩
  intro e m i
  have h:=q.gr.g.vertices e m
  cases i <;> simp [name,h]

theorem gauge (g:Gauge s t X Y W R d₀ Y' W'):
    Full t X Y W ↔ Full t X Y' W':=by
  obtain ⟨e,m,j⟩:=g.base
  apply transport_iff (d₀:=d₀) (a:=(W e).1) (b:=(W e).2)
  · have:=g.positive;grind
  · intro f n i
    have k:=g.parents _ m (name i f)
    unfold Radar.val at k
    rw [j] at k
    simp only at k
    grind only
  · intro f n
    have k:=(g.rescale f n e m).1
    rw [j] at k
    simp only at k
    grind only


theorem return_to (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W)
    (f:Full t X Y W):
    ∃δ:K,0<δ ∧ ∀{X' Y' Y₀:V→K}{W' W₀:Quad V→K×K}{R d:K},
      Gauge s t X' Y₀ W₀ R d Y' W'→Size s (move X Y X' Y') δ→
      Full t X' Y₀ W₀ ∧ depth s t X'=depth s t X ∧
      ∀{s₀:List V}{t₀:List (Quad V)},t⊆t₀→Key (Scalar t₀ X') s₀ s→
        depth s t X≤depth s₀ t₀ X'→Echoes s₀ t₀ s t X':=by
  obtain ⟨δ,p,h⟩:=freeze cp c f
  refine ⟨δ,p,?_⟩
  intro X' Y' Y₀ W' W₀ R d g z
  obtain ⟨u,k,_⟩:=h (raw_chart g.raw) z
  exact ⟨(gauge g).mpr u,k,fun a i m=>attach a i (by rw [k]; exact m)⟩

end Foyer
end
end Aperture101.Motion

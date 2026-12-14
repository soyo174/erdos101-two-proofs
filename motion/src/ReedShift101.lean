import ReedFit101
import ReedPower101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

def short (U x y:V→K) (X:K→K→K) (α:K) (p:V):K:=α*(U p-X (x p) (y p))

def debit (S w:Quad V→K×K) (M:Motor K) (α:K) (e:Quad V):K×K:=
  (α*((S e).1-M.m₀ (w e).1 (w e).2),α*((S e).2-M.b₀ (w e).1 (w e).2))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift (q:Raw s T x y w R) (c:compatible T x U V₀ w S) (M:Motor K) (α:K):
    compatible T x (short U x y M.X α) (short V₀ x y M.Y α) w (debit S w M α):=by
  intro e he i
  have a:=c e he i
  have b:=M.first (linked q he i)
  unfold short debit
  dsimp;grind

theorem rescale (h:0<α) (t:α*β=1) {a:K} (b:Box β a): Box 1 (α*a):=by
  rw [←rad_box]
  exact Std.le_trans (product (show rad α≤α by unfold rad;grind)
    ((rad_box _ _).mpr b)) (by grind)

theorem renew {a b c:K} (_m:0<β) (t:α*β=1) (e:β*ε=γ)
    (u:rad (1*(α*(a-b)-c))≤ε): Box γ (a-(b+β*c)):=by
  have k:=product (show rad β≤β by unfold rad;grind) u
  rw [e,show β*(1*(α*(a-b)-c))=a-(b+β*c) by
    rw [show β*(1*(α*(a-b)-c))=α*β*(a-b)-β*c by grind,t];grind] at k
  exact (rad_box _ _).mp k

end
end Array101.Reed
#print axioms Array101.Reed.shift
import ReedSpan101
import ReedTide101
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

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

theorem transfer (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B H:Nat) (ε:K)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε) (M:Motor K):
    ∃N:Nat,0<N ∧ ∃η:K,0<η ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Strong s T d→Height s T x y w→
      compatible T x U V₀ w S→(∀i∈s,Box 1 (U i)∧Box 1 (V₀ i))→
      Distant s x y U V₀ H ε→B*count s (fun p=>Box η (U p-M.X (x p) (y p))∧
        Box η (V₀ p-M.Y (x p) (y p)))<s.length:=by
  have ap:=brim_pos M rp
  have lp:1≤room R (brim M R):=by
    have:=OrderedRing.mul_nonneg (show 0≤brim M R by grind) (show 0≤R by grind)
    unfold room;grind
  obtain ⟨N,np,η,p,r⟩:=swell law cg bar cp _ d B H lp dp bp ep
  refine ⟨N,np,η,p,?_⟩
  intro s T x y U V₀ w S n q z h c b g
  have t (i:V) (m:i∈s):low (short U x y M.X 1) (short V₀ x y M.Y 1) (brim M R) i:=by
    obtain ⟨k,l⟩:=motorBound M rp (q.bx _ m) (h.small _ m)
    obtain ⟨a,d⟩:=b _ m
    simp only [low,short,Semiring.one_mul,←rad_box]
    exact ⟨diff ((rad_box _ _).mpr a) k,diff ((rad_box _ _).mpr d) l⟩
  have y₀:=arm q h (shift q c M 1) rp ap t
  have r₀:=r n y₀ z
    (by simpa only [short,low,Semiring.one_mul] using g M)
  unfold low short at r₀
  simpa only [Semiring.one_mul] using r₀

end
end Array101.Reed
#print axioms Array101.Reed.transfer
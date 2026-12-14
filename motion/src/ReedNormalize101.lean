import ReedShift101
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

theorem normalize (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R) (dp:0<d):Normalize V R d:=by
  obtain ⟨N,np,A,al,w₀⟩:=Wave.force law cg bar cp R d (4*d) (by grind) dp (by omega)
  have g:0<gain R:=by unfold gain;grind
  have e:0<drop R:=by unfold drop;repeat' first|apply OrderedRing.mul_pos|grind
  obtain ⟨ε,ep,t⟩:=scale_down (OrderedRing.mul_pos g (OrderedRing.mul_pos
    (show 0<A by grind) (OrderedRing.mul_pos e (show (0:K)<2 by grind)))) (show (0:K)<1 by grind)
  refine ⟨4*d,ε,ep,N+1,by omega,?_⟩
  intro s T x y w U V₀ S size q l h c no
  obtain ⟨a,p,⟨M,y₀⟩,m⟩:=twice cp no
  obtain ⟨α,b,u⟩:=scale_down (show 0<2*a by grind) (show (0:K)<1 by grind)
  refine ⟨M,α,by grind,fun i mi=>⟨rescale b u (y₀ i mi).1,rescale b u (y₀ i mi).2⟩,?_⟩
  intro P
  apply Nat.le_of_not_gt
  intro few
  have w₁:=shift q (shift q c M α) P 1
  have f:4*d*count s (fun i=>¬(Box ε (short (short U x y M.X α) x y P.X 1 i)∧
      Box ε (short (short V₀ x y M.Y α) x y P.Y 1 i)))<s.length:=by
    simpa only [short,Semiring.one_mul] using few
  have k:=steadied q h w₁ l (by omega) (w₀ (by omega) q l) al f
  have eq:(2*a)*(gain R*(A*(drop R*ε)))=a:=by
    rw [show (2*a)*(gain R*(A*(drop R*ε)))=a*(ε*(gain R*(A*(drop R*2)))) by grind,t]
    grind
  apply m
  refine ⟨combine M P (2*a),fun i mi=>?_⟩
  rw [(combine_apply ..).1,(combine_apply ..).2]
  exact ⟨renew (by grind) u eq (k i mi).1,renew (by grind) u eq (k i mi).2⟩

end
end Array101.Reed
#print axioms Array101.Reed.normalize
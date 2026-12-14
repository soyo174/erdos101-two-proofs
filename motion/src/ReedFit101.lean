import ReedMotor101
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

def near (s:List V) (x y U V₀:V→K) (δ:K):Prop:=
  ∃M:Motor K,∀p∈s,Box δ (U p-M.X (x p) (y p)) ∧ Box δ (V₀ p-M.Y (x p) (y p))

theorem distance (cp:Supremum K) (h:¬Mast.display s x y U V₀):
    ∃a:K,0<a ∧ ¬near s x y U V₀ a:=by
  apply Classical.byContradiction
  intro no
  have g (n:Nat):near s x y U V₀ (tiny K n):=Classical.byContradiction
    (fun u=>no ⟨_,tiny_pos K n,u⟩)
  obtain ⟨f,p⟩:=Classical.axiomOfChoice g
  let F (M:Motor K) (j:V×Bool):=if j.2 then M.X (x j.1) (y j.1) else M.Y (x j.1) (y j.1)
  let v (j:V×Bool):=if j.2 then U j.1 else V₀ j.1
  have u (M N:Motor K) (a:K):∃U:Motor K,∀j,F U j=F M j+a*F N j:=
    ⟨combine M N a,fun j=>by unfold F; split;exact (combine_apply ..).1;exact (combine_apply ..).2⟩
  have z (i) (m:i∈box s [true,false]):Follows free (fun n=>F (f n) i) (v i):=by
    refine Motion.tiny_touch cp (Follows.fixed free (v i)) (free.all ?_)
    intro n
    have q:=p n _ (mem_box.mp m).1
    unfold F v
    unfold Box at *;split <;> grind
  obtain ⟨M,j,_⟩:=sealedLinear (r:=[]) u ⟨_,z,by simp⟩
  apply h
  refine ⟨M,fun i m=>⟨(j (i,true) (by simp [m])).symm,(j (i,false) (by simp [m])).symm⟩⟩

theorem upper {I:Type} (l:List I) (u v:I→K):
    ∃a:K,∀i∈l,Box a (u i)∧Box a (v i):=by
  induction l with
  | nil=>exact ⟨0,by simp⟩
  | cons i l ih=>
    obtain ⟨a,h⟩:=ih
    have :=mag_nonneg a
    have :=mag_nonneg (u i)
    have :=mag_nonneg (v i)
    have :=(rad_box _ _).mp (Std.le_refl (rad a))
    refine ⟨rad a+rad (u i)+rad (v i),List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · constructor <;> rw [←rad_box] <;> grind
    intro j m
    exact ⟨(h _ m).1.widen (by unfold Box at *;grind),(h _ m).2.widen (by unfold Box at *;grind)⟩

theorem twice (cp:Supremum K) (h:¬Mast.display s x y U V₀):
    ∃a:K,0<a ∧ near s x y U V₀ (2*a) ∧ ¬near s x y U V₀ a:=by
  obtain ⟨a,b,p⟩:=distance cp h
  let M:Motor K:=⟨0,0,0,0,0,0,0,0⟩
  obtain ⟨c,t⟩:=upper s (fun i=>U i-M.X (x i) (y i)) (fun i=>V₀ i-M.Y (x i) (y i))
  have y₀ (z:K) (no:¬near s x y U V₀ z):z≤c:=by
    exact Std.not_lt.mp (fun v=>no ⟨M,fun i m=>⟨(t i m).1.widen (Std.le_of_lt v),
      (t i m).2.widen (Std.le_of_lt v)⟩⟩)
  obtain ⟨z,u,g⟩:=cp _ ⟨a,p⟩ ⟨c,y₀⟩
  have pp:=Std.lt_of_lt_of_le b (u a p)
  obtain ⟨k,q,e⟩:=scale_down (w:=(3:K)) (by grind) pp
  have w:∃d,¬near s x y U V₀ d ∧ k+k<d:=Classical.byContradiction fun no=>
    Std.not_lt.mpr (g _ (fun d n=>Std.not_lt.mp (fun y=>no ⟨_,n,y⟩))) (show k+k<z by grind)
  obtain ⟨d,h,j⟩:=w
  exact ⟨d,by grind,Classical.byContradiction (fun r=>Std.not_lt.mpr (u _ r)
    (show z<2*d by grind)),h⟩

end
end Array101.Reed
#print axioms Array101.Reed.twice
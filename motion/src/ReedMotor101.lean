import ReedHeight101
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

theorem sealedLinear {l r:List I} {y:I→K} {X:E→I→K}
    (add:∀M N:E,∀a:K,∃F:E,∀i,X F i=X M i+a*X N i)
    (h:∃f:Nat→E,(∀i∈l,Follows free (fun n=>X (f n) i) (y i)) ∧
      ∀n,∀i∈r,X (f n) i=y i):
    ∃M:E,(∀i∈l,X M i=y i) ∧ ∀i∈r,X M i=y i:=by
  induction l generalizing r with
  | nil=>obtain ⟨f,_,z⟩:=h;exact ⟨_,by simp,z 0⟩
  | cons j l ih=>
    obtain ⟨f,u,v⟩:=h
    have a:=u j List.mem_cons_self
    have q:∃g:Nat→E,(∀i∈l,Follows free (fun n=>X (g n) i) (y i)) ∧
        ∀n,∀i∈j::r,X (g n) i=y i:=by
      by_cases b:∃M:E,(∀i∈r,X M i=0) ∧ X M j≠0
      · obtain ⟨M,d,p⟩:=b
        let w:=fun n=>(y j-X (f n) j)*(X M j)⁻¹
        obtain ⟨g,y₀⟩:=Classical.axiomOfChoice (fun n=>add (f n) M (w n))
        refine ⟨g,?_,?_⟩
        · intro i z
          simp only [y₀]
          have t:=sum_limit (u _ (List.mem_cons_of_mem _ z))
            ((((Follows.fixed free (y j)).sub a).prod (Follows.fixed free (X M j)⁻¹)).prod
              (Follows.fixed free (X M i)))
          rw [show y i+(y j-y j)*(X M j)⁻¹*X M i=y i by grind] at t
          exact t
        intro n i z
        rw [y₀]
        rcases List.mem_cons.mp z with rfl|s
        · unfold w;have :=Field.inv_mul_cancel p;grind
        rw [v _ i s,d _ s];grind
      have z (n:Nat): X (f n) j=X (f 0) j:=by
        obtain ⟨M,d⟩:=add (f n) (f 0) (-1)
        apply Classical.byContradiction
        intro g
        apply b
        refine ⟨M,fun i m=>?_,?_⟩
        · rw [d,v _ i m,v _ i m];grind
        rw [d];grind
      have t:=same_limit (Follows.fixed free (X (f 0) j)) a
        ((agree_iff free _ _).mpr (free.all (fun n=>(z n).symm)))
      exact ⟨f,fun _ p=>u _ (List.mem_cons_of_mem _ p),fun n=>
        List.forall_mem_cons.mpr ⟨(z n).trans t,v n⟩⟩
    obtain ⟨M,ih₀,z⟩:=ih q
    exact ⟨M,List.forall_mem_cons.mpr ⟨z _ List.mem_cons_self,ih₀⟩,
      fun _ h=>z _ (List.mem_cons_of_mem _ h)⟩

def combine (M N:Motor K) (z:K):Motor K:=
  ⟨M.p+z*N.p,M.q+z*N.q,M.a+z*N.a,M.b+z*N.b,
    M.c+z*N.c,M.d+z*N.d,M.i+z*N.i,M.j+z*N.j⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem combine_apply (M N:Motor K) (z a b:K):
    (combine M N z).X a b=M.X a b+z*N.X a b ∧
    (combine M N z).Y a b=M.Y a b+z*N.Y a b:=by
  simp only [combine,Motor.X,Motor.Y,Pearl.xfield,Pearl.yfield];grind

end
end Array101.Reed
#print axioms Array101.Reed.sealedLinear
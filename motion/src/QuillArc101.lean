import QuillAngles101
namespace Array101.Quill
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

open Array101.Reed

open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {S:Quad V→K×K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

open Variation (tot tc tn nn mono same single parseval bessel rms)
variable {p:V} {F:List V} {v₁' v₂:V→K} {Ψ:(V→K)→Prop} {C:K}

  {W₀:List (V→K)} {z₃ v₁:V→K}
open CapVal101 (attends)
open Meridian (role_distinct)
open Wave (singlemem)
open Ripple (tot_cut Space Pack widenSpace amplify)


open Array101.Swift
section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄:K} {X W₁:Role→K}

theorem on_axis (q:K×K×K) (h:x₁≠x₂):
    slope x₁ x₂ (eval q x₁) (eval q x₂)=q.1*(x₁+x₂)+q.2.1:=by
  apply exact_hit _ _ _ _ _ h
  unfold eval;grind

theorem on_curve (q:K×K×K) (ac:x₁≠x₃) (bc:x₂≠x₃) (ad:x₁≠x₄) (bd:x₂≠x₄):
    turn x₁ x₂ x₃ x₄ (eval q x₁) (eval q x₂) (eval q x₃) (eval q x₄)=0:=by
  unfold turn
  rw [on_axis q ad,on_axis q bd,on_axis q bc,on_axis q ac]
  grind

theorem first_three (z₁ z₂ z₃:K) (ab:x₁≠x₂) (ac:x₁≠x₃) (bc:x₂≠x₃):
    ∃q:K×K×K,z₁=eval q x₁ ∧ z₂=eval q x₂ ∧ z₃=eval q x₃:=by
  let l:=slope x₁ x₂ z₁ z₂
  let r:=slope x₂ x₃ z₂ z₃
  let p:=slope x₁ x₃ l r
  let b:=l-p*(x₁+x₂)
  let c:=z₂-p*x₂^2-b*x₂
  have h:l*(x₁-x₂)=z₁-z₂:=hit _ _ _ _ ab
  have g:r*(x₂-x₃)=z₂-z₃:=hit _ _ _ _ bc
  have i:p*(x₁-x₃)=l-r:=hit _ _ _ _ ac
  have j:p*(x₁+x₂)+b=l:=by unfold b;grind
  have k:p*(x₂+x₃)+b=r:=by grind
  have o:p*x₂^2+b*x₂+c=z₂:=by unfold c;grind
  refine ⟨(p,b,c),?_,?_,?_⟩<;>unfold eval<;>dsimp only<;>grind

theorem last_unique (q:K×K×K) (ab:x₁≠x₂) (ac:x₁≠x₃) (bc:x₂≠x₃)
    (ad:x₁≠x₄) (bd:x₂≠x₄)
    (z:turn x₁ x₂ x₃ x₄ (eval q x₁) (eval q x₂) (eval q x₃) a₄=0):a₄=eval q x₄:=by
  have t:=on_curve q ac bc ad bd
  have a:=hit _ _ (eval q x₁) a₄ ad
  have b:=hit _ _ (eval q x₂) a₄ bd
  have c:=hit _ _ (eval q x₁) (eval q x₄) ad
  have d:=hit _ _ (eval q x₂) (eval q x₄) bd
  unfold turn at z t
  have e:slope x₁ x₄ (eval q x₁) a₄=slope x₁ x₄ (eval q x₁) (eval q x₄):=by grind
  grind

theorem curve_iff (D:Pen K) (ne:diverse X):
    D (Pendulum.cross X)=0 ↔ ∃q:K×K×K,∀i:Role,D (X i)=eval q (X i):=by
  rw [still D ne]
  constructor
  · intro g
    obtain ⟨q,a,b,c⟩:=first_three (D (X .A)) (D (X .B)) (D (X .C))
      (ne .A .B (by simp)) (ne .A .C (by simp)) (ne .B .C (by simp))
    rw [a,b,c] at g
    refine ⟨q,?_⟩
    intro i; cases i
    · exact a
    · exact b
    · exact c
    exact last_unique q (ne .A .B (by simp)) (ne .A .C (by simp)) (ne .B .C (by simp))
      (ne .A .D (by simp)) (ne .B .D (by simp)) g
  rintro ⟨q,t⟩
  rw [t,t,t,t]
  exact on_curve _ (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp))

end

end
end Array101.Quill
#print axioms Array101.Quill.curve_iff
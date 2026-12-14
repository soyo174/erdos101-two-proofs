import ReedSplit101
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

variable {I₀ J₀:Nat×Nat} {a₀ b₀:V} {M₀:List (Nat×Nat)}

def keep (s:List V) (T:List (Quad V)):=count s (left T)*count s (right T)
def price (D B:Nat):=(2*D)*(budget B+1)
def load (l:Nat) (N D:Nat):=2*D*l*N^2+1

theorem choose (l:List I) (f g:I→Nat) (p:n≥load l.length N D)
    (v:n^2≤D*total l f) (c:total l g≤n^2*M):
    ∃i∈l,N^2<f i ∧ g i≤(2*D)*(M+1)*f i:=by
  apply Classical.byContradiction
  intro no
  let k:=2*D*(M+1)
  have bound:k * total l f ≤ total l g+l.length*(k*N^2):=by
    rw [←Hol.total_const,←Hol.total_flat,←Hol.total_plus]
    refine Hol.total_mono _ ?_
    intro i hi
    by_cases h:N^2<f i
    · have := Nat.le_of_not_ge (show ¬g i≤k*f i from fun h'=>no ⟨i,hi,h,h'⟩)
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left ..)
  have t:2*D*l.length*N^2<n:=p
  have ss:n≤n^2:=Nat.le_self_pow (by decide:2≠0) n
  have y:=Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le t ss) (Nat.succ_pos M)
  have w:=Nat.mul_le_mul_left (2*(M+1)) v
  rw [show 2*(M+1)*(D*total l f)=k*total l f by unfold k;grind] at w
  rw [show 2*D*l.length*N^2*(M+1)=l.length*(k*N^2) by unfold k;grind] at y
  grind

theorem payments (q:Raw s T x y w R) (p:0<δ) (r:wide R<(B:K)) (h:Align T x S δ)
    (l:M₀.Nodup) : total M₀ (fun i=>keep s (select T (code H δ S i)))≤s.length^2*budget B:=by
  rw [←Nat.one_mul (Hol.total ..)]
  exact Hol.mass_le s M₀ (fun i=>left (select T (code H δ S i)))
    (fun i=>right (select T (code H δ S i))) _ _ (fun a _ b _=>by rw [Nat.one_mul];exact bill q p r h l a b)

end
end Array101.Reed
#print axioms Array101.Reed.payments
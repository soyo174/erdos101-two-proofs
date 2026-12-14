import RipplePower101
namespace Array101.Ripple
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
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

def Near (t:List (Quad V)) (x U V₀:V→K) (w S:Quad V→K×K) (η:K):Prop:=
  ∀e∈t,∀i:Role,Box η (V₀ (name i e)-(w e).1*U (name i e)-((S e).1*x (name i e)+(S e).2))

theorem Near.widen (g:Near T x U V₀ w S δ) (h:δ≤ε):Near T x U V₀ w S ε:=
  fun _ k i=>(g _ k i).widen h

theorem basin (cp:Supremum K) (R:K) (D:Nat):
    ∃C:Nat,∀N:Nat,∀ε:K,0<ε→∃M:Nat,0<M ∧ ∃η:K,0<η ∧
      ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      Raw s T x y w R→M≤s.length→s.length^2≤D*T.length→
      bounded T w R→bounded T S R→(∀p∈s,Box R (U p))→Near T x U V₀ w S η→
      ∃u:List V,u.Sublist s ∧ ∃L:List (Quad V),L.Sublist T ∧
        Raw u L x y w R ∧ N≤u.length ∧ u.length^2≤C*L.length ∧ diam L w ε ∧ diam L S ε:=by
  obtain ⟨B,b⟩:=arch cp (wide R)
  refine ⟨tax (tax D B) B,?_⟩
  intro N ε p
  obtain ⟨δ,a,c⟩:=scale_down (w:=(2:K)) (by grind) p
  obtain ⟨ρ,j,r⟩:=scale_down (w:=2*(rad R+2)) (by have:=mag_nonneg R;grind) a
  obtain ⟨n,g,l⟩:=grid (V:=V) cp b a R N (tax D B)
  obtain ⟨m,h,k⟩:=grid (V:=V) cp b j R n D
  refine ⟨m,h,ρ,j,?_⟩
  intro s T x y U V₀ w S raw len den f q u v
  have w₀:Align T x w ρ:=by
    intro e me z mz i j t
    have r:=raw.sh _ me _ (Meridian.chosen i e)
    have z₀:=raw.sh _ mz _ (Meridian.chosen j z)
    rw [←t] at z₀
    unfold Box;grind
  obtain ⟨z,o,G,sub,g₀,hi,large,w₁⟩:=k raw len den f w₀
  have a₀:Align G x S δ:=by
    intro e me t mt i i' d
    have eq:=v _ (sub.subset me) i
    have q':=v _ (sub.subset mt) i'
    rw [←d] at q'
    have j₀:= (rad_box _ _).mpr (u _ (Meadow.seen raw (sub.subset me) i))
    have t₀:rad (((w t).1-(w e).1)*U (name i e))≤δ-(ρ+ρ):=by
      rw [mag_mul]
      apply Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right
        ((rad_box _ _).mpr (w₁ _ mt _ me).1) (mag_nonneg _))
      have k:=OrderedRing.mul_le_mul_of_nonneg_left j₀ (show 0≤ρ by grind)
      have b:=OrderedRing.mul_le_mul_of_nonneg_left (show R≤rad R by unfold rad;grind)
        (show 0≤ρ by grind)
      have :=OrderedRing.mul_nonneg (mag_nonneg R) (show 0≤ρ by grind)
      grind
    rw [rad_box] at t₀
    unfold Box at eq q' t₀ ⊢
    grind
  obtain ⟨z',o',L',sub',g₁,k',large',w₂⟩:=l g₀ hi large (fun _ m=>q _ (sub.subset m)) a₀
  refine ⟨_,o'.trans o,_,sub'.trans sub,g₁,k',large',?_,?_⟩
  · intro e me t mt
    have y:=OrderedRing.mul_nonneg (mag_nonneg R) (show 0≤ρ by grind)
    obtain ⟨l,h⟩:=w₁ _ (sub'.subset me) _ (sub'.subset mt)
    exact ⟨l.widen (by grind),h.widen (by grind)⟩
  intro e me t mt
  obtain ⟨l,h⟩:=w₂ _ me _ mt
  exact ⟨l.widen (by grind),h.widen (by grind)⟩

end
end Array101.Ripple
#print axioms Array101.Ripple.basin
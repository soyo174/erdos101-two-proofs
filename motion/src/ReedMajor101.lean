import ReedArm101
import ReedDeck101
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

theorem crowded {E:Type} {L:List E} {P:E→Prop} (b:count L P<L.length)
    (h:∀e∈L,P e):False:=by
  have z:select L P=L:=List.filter_eq_self.mpr (fun _ m=>by simp [h _ m])
  change (select L P).length<L.length at b
  rw [z] at b;omega

theorem major (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (i:Role) (rp:1≤R) (ep:0<η):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Arm s T x y U V₀ w S R→
      D*count T (fun e=>low U V₀ δ (name i e) ∧ η≤rad (S e).1)<s.length^2:=by
  obtain ⟨B,l⟩:=basin (V:=V) cp R D
  obtain ⟨n,_,ε,p,u⟩:=solo_rare law cg bar cp R B 1 i
  obtain ⟨δ,d,t⟩:=scale_down (w:=7+R) (by grind) (OrderedRing.mul_pos ep p)
  obtain ⟨N,j,k⟩:=l n _ d
  refine ⟨_,j,δ,d,?_⟩
  intro s T x y U V₀ w S b a
  apply Nat.lt_of_not_ge
  intro h
  let E:=select T (fun e=>low U V₀ δ (name i e) ∧ η≤rad (S e).1)
  have v:E.Sublist T:=List.filter_sublist
  obtain ⟨s',_,T',v',q,g,r,_,f⟩:=k (S:=S) (a.raw.restrict v) b h
    (fun _ h=>a.cap _ (v.subset h)) (fun _ h=>a.vel _ (v.subset h)) a.upper
    (fun _ h=>a.pass _ (v.subset h))
  have nz:=u g r q 0
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos (show 0<T'.length by omega)
  have e' i hi:=(v'.trans v).subset (a:=i) hi
  have f' i hi:=(select_in (v'.subset (a:=i) hi)).2
  apply crowded (P:=fun h=>Box ε (x (name i h)-x (name i e))) (L:=T')
  · simpa using u g r q (x (name i e))
  intro h m'
  exact a.sweep (e' _ m) (e' _ m') (f' _ m).1 (f' _ m').1
    (f _ m' _ m).1 (f _ m' _ m).2 (f' _ m).2 ep t

end
end Array101.Reed
#print axioms Array101.Reed.major
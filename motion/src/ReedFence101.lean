import ReedMajor101
import ReedSide101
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

theorem purse {E:Type} {L:List E} {A B C:E→Prop}
    (a:2*D*count L A<N) (b:2*D*count L B<N)
    (c:∀e,C e→A e ∨ B e):D*count L C<N:=by
  have r:count L C≤count L A+count L B:=by
    rw [count_total,count_total,count_total,←total_plus]
    apply total_mono;intro i _;have:=c i;unfold yes;grind
  have z:=Nat.mul_le_mul_left D r
  rw [Nat.mul_add] at z
  rw [Nat.mul_assoc] at a b
  omega

def fault (U V₀:V→K) (δ ε:K) (r:List (Role×Role)) (e:Quad V):=
  ∃p∈r,low U V₀ δ (name p.1 e) ∧ ¬low U V₀ ε (name p.2 e)

theorem fence (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d D:Nat) (i j:Role) (rp:1≤R) (dp:0<d) (pp:0<D) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Arm s T x y U V₀ w S R→Strong s T d→
      D*count T (fun e=>low U V₀ δ (name i e) ∧ ¬low U V₀ ε (name j e))<s.length^2:=by
  obtain ⟨M,mp,A,ap,h⟩:=Wave.force law cg bar cp R d (2*D) (by grind) dp (by omega)
  obtain ⟨η,g,k⟩:=scale_down (OrderedRing.mul_pos (show 0<gain R by unfold gain;grind)
    (OrderedRing.mul_pos (show 0<A by grind)
      (OrderedRing.mul_pos (show 0<2*R by grind) (show 0<2*R+3 by grind)))) ep
  have eq:gain R*(A*(2*R*(2*R+3)*η))=ε:=by rw [←k];grind
  obtain ⟨N,u,δ,q,r⟩:=major law cg bar cp R (2*D) i rp g
  refine ⟨M+N,by omega,if δ≤η then δ else η,by split <;> grind,?_⟩
  intro s T x y U V₀ w S n l z
  refine purse (r (by omega) l)
    (minor l i j (h (by omega) l.raw z) ap eq (by omega)) ?_
  intro e a
  by_cases b:η≤rad (S e).1
  · exact .inl ⟨low_widen (by split <;> grind) _ a.1,b⟩
  exact .inr ⟨low_widen (by split <;> grind) _ a.1,a.2,Std.not_le.mp b⟩


theorem fences (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d D:Nat) (l:List (Role×Role))
    (rp:1≤R) (dp:0<d) (pp:0<D) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Arm s T x y U V₀ w S R→Strong s T d→
      D*count T (fault U V₀ δ ε l)<s.length^2:=by
  induction l generalizing D with
  | nil=>
    refine ⟨1,by omega,ε,ep,Std.le_refl _,?_⟩
    intro s T x y U V₀ w S n _ _
    have z:count T (fault U V₀ ε ε [])=0:=by
      apply List.length_eq_zero_iff.mpr
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ h=>by
        obtain ⟨_,p,_⟩:=(select_in h).2;simp at p
    rw [z,Nat.mul_zero];exact Nat.pow_pos n
  | cons a l ih=>
    obtain ⟨N,u,δ,v,g⟩:=fence law cg bar cp R d (2*D) a.1 a.2 rp dp (by omega) ep
    obtain ⟨M,p,η,z,h,t⟩:=ih (2*D) (by omega)
    refine ⟨M+N,by omega,if δ≤η then δ else η,by split <;> grind,by split <;> grind,?_⟩
    intro s T x y U V₀ w S n l' q
    refine purse (g (by omega) l' q) (t (by omega) l' q) ?_
    rintro e ⟨p,f,b,r⟩
    rcases List.mem_cons.mp f with rfl|m
    · exact .inl ⟨low_widen (by split <;> grind) _ b,r⟩
    exact .inr ⟨_,m,low_widen (by split <;> grind) _ b,r⟩

end
end Array101.Reed
#print axioms Array101.Reed.fences
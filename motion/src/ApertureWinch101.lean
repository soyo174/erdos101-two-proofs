import ApertureJunco101
/- Simultaneous bounded-cost projection to motions with zero vertical values on the prescribed support. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}

abbrev Sheet (V K:Type):=List (V×Mode V K)

def play : Sheet V K→Mode V K→Mode V K
  | [],r=>r
  | (p,h)::l,r=>play l (reset r h (r.v p))

def stopped (F:List V) (r:Mode V K):=∀i∈F,r.v i=0

def good (s:List V):Sheet V K→List V
  | []=>[]
  | (p,h)::l=>if Quiet s h then p::good s l else good s l

def spent (s:List V):Sheet V K→Nat
  | []=>0
  | (_,h)::l=>if Quiet s h then spent s l else spent s l+1

structure Register (s F:List V) (P:Mode V K→Prop) (l:Sheet V K):Prop where
  inside:∀a∈l,P a.2
  trail:(good s l).Sublist F
  count:spent s l+(good s l).length≤F.length
  unique:∀r,P r→Quiet s r→stopped (good s l) r→stopped F r
  paid:∀r,P r→∀a:K,0≤a→Small s r a→
    P (play l r) ∧ stopped F (play l r) ∧ Small s (play l r) (3^(spent s l)*a)

theorem register (cp:Supremum K) (b:LinearFamily P) (s F:List V):
    ∃l:Sheet V K,Register s F P l:=by
  induction F generalizing P with
  | nil=>
    refine ⟨[],?_,List.Sublist.refl _,by simp [spent,good],?_,?_⟩
    · simp
    · simp [stopped]
    · intro r z a _ q
      exact ⟨z,by simp [stopped,play],by rw [spent,Semiring.pow_zero,Semiring.one_mul,play];exact q⟩
  | cons p F ih=>
    by_cases always:∀h,P h→h.v p=0
    · obtain ⟨l,r⟩:=ih b
      refine ⟨l,r.inside,List.Sublist.cons _ r.trail,by have:=r.count;simp;omega,?_,?_⟩
      · intro v z k y i w
        rcases List.mem_cons.mp w with j|j
        · rw [j]; exact always v z
        exact r.unique v z k y i j
      · intro v z a d u
        obtain ⟨h₁,h₂,h₃⟩:=r.paid v z a d u
        refine ⟨h₁,?_,h₃⟩
        intro i w
        rcases List.mem_cons.mp w with j|j
        · rw [j]; exact always _ h₁
        exact h₂ i j
    obtain ⟨l,r⟩:=ih (b.fixed p)
    by_cases vertical:∃h,P h ∧ h.v p≠0 ∧ Quiet s h
    · obtain ⟨u,v,ne,w⟩:=vertical
      let h:=scale u (u.v p)⁻¹
      have q:Quiet s h:=by
        intro i m
        simp only [h,scale,w i m]
        grind
      have y:P h:=b.scale_ok v _
      have d:h.v p=1:=Field.inv_mul_cancel ne
      refine ⟨(p,h)::l,?_,?_,?_,?_,?_⟩
      · intro a m
        rcases List.mem_cons.mp m with e|e
        · rw [e];exact y
        exact (r.inside a e).1
      · rw [good,if_pos q]
        exact List.Sublist.cons_cons _ r.trail
      · have:=r.count
        simp only [good,spent,if_pos q,List.length_cons]
        omega
      · rw [good,if_pos q]
        intro a m k z i g
        rcases List.mem_cons.mp g with e|e
        · exact z _ (by simp [e])
        exact r.unique a ⟨m,z p (by simp)⟩ k (fun j t=>z j (by simp [t])) i e
      · intro a m x x₁ x₂
        let a':=reset a h (a.v p)
        have a₁:Fixed P p a':=⟨b.reset_ok m y _,reset_zero p a h d⟩
        have a₂:Small s a' x:=by
          intro i g
          change rad ((reset a h (a.v p)).u i)≤x
          rw [reset_quiet q _ _ i g]
          exact x₂ i g
        obtain ⟨t,j,k⟩:=r.paid a' a₁ x x₁ a₂
        rw [play,spent,if_pos q]
        refine ⟨t.1,?_,k⟩
        intro i g
        rcases List.mem_cons.mp g with e|e
        · rw [e];exact t.2
        exact j i e
    have z:∀h,P h→Quiet s h→h.v p=0:=
      fun h v w=>Classical.byContradiction (fun ne=>vertical ⟨h,v,ne,w⟩)
    have exists₁:∃h,P h ∧ h.v p≠0:=by
      apply Classical.byContradiction
      intro no
      exact always fun h u=>Classical.byContradiction (fun ne=>no ⟨h,u,ne⟩)
    obtain ⟨h,y,d,f⟩:=bound_normal cp b p z exists₁
    have q:¬Quiet s h:=fun w=>vertical ⟨h,y,by rw [d];grind,w⟩
    refine ⟨(p,h)::l,?_,?_,?_,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with e|e
      · rw [e];exact y
      exact (r.inside a e).1
    · rw [good,if_neg q]
      exact List.Sublist.cons _ r.trail
    · have:=r.count
      simp only [good,spent,if_neg q,List.length_cons]
      omega
    · rw [good,if_neg q]
      intro a m k u i g
      rcases List.mem_cons.mp g with e|e
      · rw [e]; exact z _ m k
      exact r.unique a ⟨m,z _ m k⟩ k u i e
    · intro a m x x₁ x₂
      let a':=reset a h (a.v p)
      have a₁:Fixed P p a':=⟨b.reset_ok m y _,reset_zero p a h d⟩
      obtain ⟨t,j,k⟩:=r.paid a' a₁ _ (by grind : 0≤3*x) (reset_small x₂ (f a m x x₁ x₂))
      rw [play,spent,if_neg q,Semiring.pow_succ,Semiring.mul_assoc]
      refine ⟨t.1,?_,k⟩
      intro i g
      rcases List.mem_cons.mp g with e|e
      · rw [e];exact t.2
      exact j i e

end Compression
end Ridge
end
end Aperture101.Motion

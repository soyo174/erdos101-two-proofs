import ApertureDrill101
/- A triangular family of normal variations needs at least as many independent parameters. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

def Spout (D:Pen K) (S:K→Prop) (s x y:K) (n:Nat):Prop:=
  ∀j:Nat,j≤n→∃P:Pen K,P.quiet S ∧ quiet D s x y P j ∧ normal D s x y P j≠0

structure Gauge (K:Type) [Field K] where
  read:Pen K→K
  law:∀P Q a,read (P.minus Q a)=read P-a*read Q

def compare (u v:Gauge K) (a:K):Gauge K where
  read P:=u.read P-a*v.read P
  law P Q t:=by rw [u.law,v.law];grind

def observe (x:K):Gauge K where
  read P:=P x
  law _ _ _:=rfl

def governs (D:Pen K) (S:K→Prop) (s x y:K) (n:Nat) (L:List (Gauge K)):Prop:=
  ∀P:Pen K,P.quiet S→(∀u∈L,u.read P=0)→∀j:Nat,j≤n→normal D s x y P j=0

theorem rows (q:Spout D S s x y n) (L:List (Gauge K)) (u:governs D S s x y n L):
    n<L.length:=by
  induction n generalizing L with
  | zero=>
    by_cases h:L=[]
    · obtain ⟨P,r,_,nz⟩:=q 0 (Nat.le_refl _)
      exact (nz (u P r (by simp [h]) 0 (Nat.le_refl _))).elim
    exact List.length_pos_iff.mpr h
  | succ n ih=>
    obtain ⟨Q,r,f,nz⟩:=q (n+1) (Nat.le_refl _)
    have hit:∃v∈L,v.read Q≠0:=by
      apply Classical.byContradiction
      intro p
      apply nz
      exact u Q r (fun v h=>Classical.byContradiction (fun t=>p ⟨v,h,t⟩)) _ (Nat.le_refl _)
    obtain ⟨v,h,c⟩:=hit
    let cost (a:Gauge K):=compare a v (a.read Q*(v.read Q)⁻¹)
    let L':=(L.erase v).map cost
    have g:governs D S s x y n L':=by
      intro P p t j e
      let b:=v.read P*(v.read Q)⁻¹
      have cut:∀a∈L,a.read (P.minus Q b)=0:=by
        intro a ha
        rw [a.law]
        have inv:=Field.mul_inv_cancel c
        by_cases d:a=v
        · rw [d];unfold b;grind
        have o:=t (cost a) (List.mem_map_of_mem ((List.mem_erase_of_ne d).mpr ha))
        change a.read P-a.read Q*(v.read Q)⁻¹*v.read P=0 at o
        unfold b
        grind
      have Y:=u _ (p.sub r _) cut j (by omega)
      have z:quiet D s x y Q j:=fun i a=>f i (by omega)
      rw [scale _ z,f j (by omega)] at Y
      grind
    have a:=ih (fun j e=>q j (by omega)) L' g
    rw [show L'.length=L.length-1 by simp only [L',List.length_map,List.length_erase_of_mem h]] at a
    omega

theorem rank (ch:Unramified K) (q:Spout D S s x y n)
    (h:∀j:Nat,j≤n→Dep (Gen S l) (power D x j) ∧ Dep (Gen S l) (power D y j)):
    n<l.length:=by
  have f:governs D S s x y n (l.map observe):=by
    intro P p e j a
    have u:=p.gen (l:=l) (fun i b=>e _ (List.mem_map_of_mem (f:=observe) b))
    have w:iter D P j x=0:=iter_nul (fun k b=>u.dep ch (Gen.base _ _) (h k (Nat.le_trans b a)).1)
    have r:iter D P j y=0:=iter_nul (fun k b=>u.dep ch (Gen.base _ _) (h k (Nat.le_trans b a)).2)
    unfold normal; rw [r,w];grind
  simpa only [List.length_map] using rows q _ f
end Pendulum

end
end Aperture101.Motion

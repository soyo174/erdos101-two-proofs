import ApertureSilent101
/- An affine expression of an algebraic height at a free pair descends to constant coefficients. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

theorem affine_test (s:Base S) (p:Free S [x,y]) (a:S u) (b:S v) (j:S w)
    (q:u*x+v*y+w=0):u=0 ∧ v=0 ∧ w=0:=by
  have m(r z:K)(r':S r)(z':S z): u*r+v*z=0:=by
    obtain ⟨D,h,hx,hy⟩:=pair_diff s p r' z'
    have t:=Gen.base S [x,y]
    have x₀:Gen S [x,y] x:=Gen.has _ (by simp)
    have y₀:Gen S [x,y] y:=Gen.has _ (by simp)
    have e:=congrArg D.fn q
    rw [D.add t (t.add (t.mul (Gen.sub _ _ a) x₀) (t.mul (Gen.sub _ _ b) y₀)) (Gen.sub _ _ j),
      D.add t (t.mul (Gen.sub _ _ a) x₀) (t.mul (Gen.sub _ _ b) y₀),
      D.mul (Gen.sub _ _ a) x₀,D.mul (Gen.sub _ _ b) y₀,
      h _ a,h _ b,h _ j,hx,hy,D.zero t] at e
    grind
  have:=m _ _ s.one s.zero
  have:=m _ _ s.zero s.one
  grind

theorem stay_pair (s:Base S) (p:Free S [x,y]) (D:Diff S):
    ∃E:Diff (Gen S [x,y]),Keeps D E ∧ E.fn x=0 ∧ E.fn y=0:=by
  cases p with
  | cons x₀ h=>
    cases h with
    | cons y₀ h=>
      obtain ⟨P,f,t⟩:=extend_one s (Gen.base _ _).zero (independent D s x₀ _)
      obtain ⟨Q,g,u⟩:=extend_one (Gen.base _ _) (Gen.base _ _).zero
        (independent P (Gen.base _ _) y₀ _)
      rw [←adjoin]
      exact ⟨Q,fun _ m=>(g (Gen.sub _ _ m)).trans (f m),(g (Gen.has _ (by simp))).trans t,u⟩

theorem stays_affine (c:Unramified K) (s:Base T) (h:Below S T) (p:Free T [x,y])
    (a:T u) (b:T v) (j:T w) (d:Dep (Gen S [x,y]) (u*x+v*y+w))
    (D:Diff T) (f:∀a,S a→D.fn a=0):
    D.fn u=0 ∧ D.fn v=0 ∧ D.fn w=0:=by
  obtain ⟨E,k,i,l⟩:=stay_pair s p D
  have t:=Gen.base T [x,y]
  have x₀:Gen T [x,y] x:=Gen.has _ (by simp)
  have y₀:Gen T [x,y] y:=Gen.has _ (by simp)
  have a₀:=t.mul (Gen.sub _ _ a) x₀
  have b₀:=t.mul (Gen.sub _ _ b) y₀
  have z:=E.flux.over c t (h.trans (Gen.sub _ _)) x₀ y₀
    (t.add (t.add a₀ b₀) (Gen.sub _ _ j)) (fun _ m=>(k (h m)).trans (f _ m)) i l d
  rw [E.add t (t.add a₀ b₀) (Gen.sub _ _ j),E.add t a₀ b₀,
    E.mul (Gen.sub _ _ a) x₀,E.mul (Gen.sub _ _ b) y₀,k a,k b,k j,i,l,
    Semiring.mul_zero,Semiring.mul_zero,Semiring.add_zero,Semiring.add_zero] at z
  exact affine_test s p (D.val a) (D.val b) (D.val j) z

theorem descend_plane (c:Unramified K) (s:Base S) (t:Base T) (h:Below S T)
    (p:Free T [x,y]) (a:T u) (b:T v) (j:T w) (d:Dep (Gen S [x,y]) (u*x+v*y+w)):
    Dep S u ∧ Dep S v ∧ Dep S w:=by
  let l:=[u,v,w]
  have i:Below (Gen S l) T:=Gen.into t h (by simp [l,a,b,j])
  have p₀:=Dial.free_below i p
  have each (x:K) (m:x∈l):Dep S x:=by
    apply Classical.byContradiction
    intro e
    obtain ⟨D,k,t⟩:=move_one c s e m
    obtain ⟨q,r,z⟩:=stays_affine c (Gen.base S l) (Gen.sub _ _) p₀
      (Gen.has _ (by simp [l])) (Gen.has _ (by simp [l])) (Gen.has _ (by simp [l])) d D k
    have ne:=c 1 (by omega)
    simp only [Semiring.natCast_succ,Semiring.natCast_zero] at ne
    simp [l] at m
    grind
  exact ⟨each _ (by simp [l]),each _ (by simp [l]),each _ (by simp [l])⟩

end
end Aperture101.Motion

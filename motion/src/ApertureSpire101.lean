import ApertureAtrium101
/- On a free plane, dependence only on a*x+b forces the derivative constraints for descending a Motor. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Atrium
open Array101.Swift (Pen Map2 Know Arena directions)
open Array101.Pearl (xfield yfield)
variable {P Q L:Pen K} {a₀ b₀ u₀ v₀ x₀ y₀:K} {M:Motor K} {A:List (K×K×K)} {o:Bool}

theorem upgrade (ch:Unramified K) (b:Base S) (f:Free S l) (g:Base T) (a:Below T (Know S)):Free T l:=by
  induction f generalizing T with
  | nil=>exact .nil
  | @cons F x l p _ ih=>
    apply Free.cons
    · obtain ⟨H,u,n⟩:=Array101.Swift.soar ch b p
      intro v
      have h:H.quiet T:=fun _ e=>a e H u
      have t:=h.dep ch g v
      grind
    apply ih (Gen.base _ _) (Gen.base _ _)
    apply Gen.into (Know.base _) (a.trans (Know.into (show Below F (Know (Gen F [x]))
      from Arena.sub _ _)))
    exact fun _ e=>Arena.has _ e

theorem cubic (b:Base T) (n:¬Dep T x) (h₁:T a) (h₂:T c) (h₃:T d) (h₄:T e)
    (eq:a+c*x+d*x*x+e*x*x*x=0):a=0 ∧ c=0 ∧ d=0 ∧ e=0:=by
  have:=cubic_drop b n h₁ (b.sub b.zero h₂) h₃ (b.sub b.zero h₄) (by grind only)
  grind only

theorem quad (b:Base T) (n:¬Dep T x) (h₁:T a) (h₂:T c) (h₃:T d)
    (eq:a+c*x+d*x*x=0):a=0 ∧ c=0 ∧ d=0:=by
  have:=cubic b n h₁ h₂ h₃ b.zero (by grind only)
  grind only

def jets (P Q:Pen K) (x:K) (M:Motor K):Motor K:=
  ⟨P M.p-x*Q M.p,P M.q-x*Q M.q,P M.a-x*Q M.a,P M.b-x*Q M.b,
   P M.c-x*Q M.c,P M.d-x*Q M.d,P M.i-x*Q M.i,P M.j-x*Q M.j⟩

theorem compare (b:Base T) (h:Stamps T M) (p:P.stable T) (q:Q.stable T)
    (f:Free T [y,x]) (u:(jets P Q x M).X x y=0) (v:(jets P Q x M).Y x y=0):
    Gloss P Q M:=by
  obtain ⟨p₀,q₀,a₀,b₀,c₀,d₀,i₀,j₀⟩:=h
  cases f with
  | cons m r=>
    cases r with
    | cons n _=>
      let F:=Gen T [y]
      have k:=Gen.base T [y]
      have l:Below T F:=Gen.sub _ _
      have i:F y:=Gen.has _ (by simp)
      simp only [jets,Motor.X,Motor.Y,xfield,yfield] at u v
      obtain ⟨a₁,a₂,a₃,a₄⟩:=cubic k n
        (k.add (l (p p₀)) (k.mul (l (p b₀)) i))
        (k.add (l (b.sub (p a₀) (q p₀))) (k.mul (l (b.sub (p j₀) (q b₀))) i))
        (k.sub (l (b.sub (p i₀) (q a₀))) (k.mul (l (q j₀)) i))
        (l (b.sub b.zero (q i₀))) (by grind only)
      obtain ⟨b₁,b₂,b₃⟩:=quad k n
        (k.add (k.add (l (p q₀)) (k.mul (l (p d₀)) i)) (k.mul (k.mul (l (p j₀)) i) i))
        (k.sub (k.add (l (b.sub (p c₀) (q q₀))) (k.mul (l (b.sub (p i₀) (q d₀))) i))
          (k.mul (k.mul (l (q j₀)) i) i))
        (l (b.sub b.zero (q c₀))) (by grind only)
      have g₁:=quad b m (p p₀) (p b₀) b.zero (by grind only)
      have g₂:=quad b m (b.sub (p a₀) (q p₀)) (b.sub (p j₀) (q b₀)) b.zero (by grind only)
      have g₃:=quad b m (b.sub (p i₀) (q a₀)) (b.sub b.zero (q j₀)) b.zero (by grind only)
      have g₄:=quad b m (p q₀) (p d₀) (p j₀) b₁
      have g₅:=quad b m (b.sub (p c₀) (q q₀)) (b.sub (p i₀) (q d₀))
        (b.sub b.zero (q j₀)) (by grind only)
      unfold Gloss
      grind only

end Atrium
end
end Aperture101.Motion

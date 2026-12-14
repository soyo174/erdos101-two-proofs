import ApertureStalk101
/- A nonzero center constraint seen through six anchors imposes one common augmented motor on a whole generic triple. -/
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
variable {B:List (K×K)} {x₁ x₂ y₁ y₂ z₁ z₂ s t:K}
open Ridge Meridian
variable {F:ChartCoef K} {P₀ Q₀ H₀:Target K} {u₁ u₂:ExpKey}

def sheet (a b c d:K) (p:Target K):Prop:=
    p.y=a*p.x+b ∧ p.v-a*p.u=c*p.x+d

theorem Leash.move (ch:Unramified K) (s:Base S) (t:Base T) (g:Below S T)
    (f:entries S n (4+2*B.length) F) (l:Free T (arm B a b P₀.x y z))
    (e:P₀.y=a*P₀.x+b) (w:Leash S T n F (aug B P₀.x) P₀):
    live T B a b P₀.x P₀.u P₀.v:=by
  let L:=pinboard (aug B P₀.x) P₀
  have j:=tip_free t l
  have u:Free T L:=by
    apply rank_transport t j (by simp [tip,L,pinboard])
    intro i m
    exact Gen.has _ (by simp [L,pinboard,tip,e] at m ⊢;grind only)
  have v:=w.control ch s t g (by simpa [aug] using f) u
  have r:Below (Arena T L) (Arena T (tip B a b P₀.x)):=by
    apply Arena.absorb (Arena.sub _ _)
    intro i m
    exact Arena.has _ (by simp [L,pinboard,tip,e] at m ⊢;grind only)
  exact ⟨r v.1,r v.2⟩

theorem cycle (s:Base S) (f:Free S (arm B a b x y z)):
    Free S (arm B a b y z x):=by
  apply rank_transport s f (by simp [arm])
  exact fun _ w=>Gen.has _ (by simp [arm] at w ⊢;grind only)

def Tagged (M:Motor K) (A:List (Rail K)) (l:List K) (p:Target K):Prop:=
  painted M A p.x p.y l p.u p.v

theorem landed (ch:Unramified K) (s:Base S) (t:Base T) (g:Below S T)
    (f:entries S n (4+2*B.length) F) (l:Free T (arm B a b P₀.x Q₀.x H₀.x))
    (h₁:sheet a b c d P₀) (h₂:sheet a b c d Q₀) (h₃:sheet a b c d H₀)
    (w₁:Leash S T n F (aug B P₀.x) P₀)
    (w₂:Leash S T n F (aug B Q₀.x) Q₀)
    (w₃:Leash S T n F (aug B H₀.x) H₀):
    ∃M:Motor K,∃A:List (Rail K),Stamps (Know T) M ∧ Marked (Know T) A ∧ A.length=B.length ∧
      Tagged M A (aug B P₀.x) P₀ ∧ Tagged M A (aug B Q₀.x) Q₀ ∧ Tagged M A (aug B H₀.x) H₀:=by
  obtain ⟨M,A,u,v,o,r,y,z⟩:=many_triple ch t l
    (w₁.move ch s t g f l h₁.1)
    (w₂.move ch s t g f (cycle t l) h₂.1)
    (w₃.move ch s t g f (cycle t (cycle t l)) h₃.1)
    h₁.2 h₂.2 h₃.2
  refine ⟨M,A,u,v,o,?_⟩
  rw [←h₁.1] at r
  rw [←h₂.1] at y
  rw [←h₃.1] at z
  exact ⟨r,y,z⟩

end Atrium
end
end Aperture101.Motion

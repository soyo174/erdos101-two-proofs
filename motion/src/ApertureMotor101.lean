import ApertureReeds101
/- An infinitesimal projective change admits a relative second-jet correction, even at every accidentally fixed point. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Pearl (xfield yfield)
variable {D:Diff T} {p q:K}

structure Motor (K:Type) where
  p:K
  q:K
  a:K
  b:K
  c:K
  d:K
  i:K
  j:K

namespace Motor

variable (M:Motor K)

def X (x y:K):K:=xfield M.p M.a M.b M.i M.j x y
def Y (x y:K):K:=yfield M.q M.c M.d M.i M.j x y

def Xx (x y:K):K:=M.a+(M.i*x+M.j*y)+M.i*x
def Xy (x:K):K:=M.b+M.j*x
def Yx (y:K):K:=M.c+M.i*y
def Yy (x y:K):K:=M.d+(M.i*x+M.j*y)+M.j*y

def m₀ (p q:K):K:=M.c-p*M.a+(M.d-p*M.b)*p+q*(M.i+p*M.j)
def b₀ (p q:K):K:=M.q-p*M.p+(M.d-p*M.b)*q+q*M.j*q

def H (p q:K):K:=M.d+2*M.j*q-p*M.b
def G (p:K):K:=M.i+p*M.j

def a₁ (p q c d:K):K:=c*(M.a+M.b*p+M.j*q-M.H p q)-d*M.G p
def a₂ (p q c d:K):K:=c*(M.p+M.b*q)-d*M.H p q

def current (D:Diff T) (x y:K):Jet K:=
  let u:=D.fn x-M.X x y
  let v:=D.fn y-M.Y x y
  ⟨u,v,D.fn u-(M.Xx x y*u+M.Xy x*v),D.fn v-(M.Yx y*u+M.Yy x y*v)⟩

def script8:List K:=[M.p,M.q,M.a,M.b,M.c,M.d,M.i,M.j]

theorem first (e:y=p*x+q):
    M.Y x y-p*M.X x y=M.m₀ p q*x+M.b₀ p q:=by
  subst y
  unfold Y X yfield xfield m₀ b₀
  grind

theorem normal (e:y=p*x+q):
    M.Yx y-p*M.Xx x y+p*(M.Yy x y-p*M.Xy x)=M.m₀ p q:=by
  subst y
  unfold Yx Xx Yy Xy m₀
  grind

theorem control (e:y=p*x+q):
    c*M.X x y-(M.Yy x y-p*M.Xy x)*(c*x+d)=M.a₁ p q c d*x+M.a₂ p q c d:=by
  subst y
  unfold X xfield Yy Xy a₁ a₂ H G
  grind

theorem acceleration (e:y=p*x+q)
    (mx:z=u+M.X x y) (my:v=p*u+c*x+d)
    (k:w=c+M.m₀ p q)
    (r:i=p*j+w*u+a*x+c*z+b):
    i-(M.Yx y*u+M.Yy x y*v)=p*(j-(M.Xx x y*u+M.Xy x*v))+2*c*u+
      (a+M.a₁ p q c d)*x+(b+M.a₂ p q c d):=by
  have h:=M.normal e
  have t:=M.control (d:=d) (c:=c) e
  grind

theorem X_mem (s:Base T) (h:∀i∈M.script8,T i) (u:T x) (v:T y):T (M.X x y):=by
  unfold script8 at h
  simp at h
  obtain ⟨p,_,a,b,_,_,i,j⟩:=h
  exact s.add (s.add (s.add p (s.mul a u)) (s.mul b v)) (s.mul (s.add (s.mul i u) (s.mul j v)) u)

theorem slope_mem (s:Base T) (h:∀i∈M.script8,T i) (u:T p) (v:T q):
    T (M.m₀ p q) ∧ T (M.b₀ p q):=by
  unfold script8 at h
  simp at h
  obtain ⟨l,r,a,b,c,d,i,j⟩:=h
  exact ⟨s.add (s.add (s.sub c (s.mul u a)) (s.mul (s.sub d (s.mul u b)) u))
      (s.mul v (s.add i (s.mul u j))),
    s.add (s.add (s.sub r (s.mul u l)) (s.mul (s.sub d (s.mul u b)) v))
      (s.mul (s.mul v j) v)⟩

theorem current_eq (D:Diff T) (s:Base T) (h:∀i∈M.script8,T i)
    (p₀:T p) (q₀:T q) (x₀:T x)
    (e:y=p*x+q) (l:c=D.fn p-M.m₀ p q) (j:d=D.fn q-M.b₀ p q):
    (M.current D x y).dy=p*(M.current D x y).dx+c*x+d ∧
    (M.current D x y).ay=p*(M.current D x y).ax+2*c*(M.current D x y).dx+
      (D.fn c+M.a₁ p q c d)*x+(D.fn d+M.a₂ p q c d):=by
  have y₀:T y:=e.symm ▸ s.add (s.mul p₀ x₀) q₀
  have hx:=s.sub (D.val x₀) (M.X_mem s h x₀ y₀)
  have hn:=M.slope_mem s h p₀ q₀
  have h₁:T c:=l.symm ▸ s.sub (D.val p₀) hn.1
  have h₂:T d:=j.symm ▸ s.sub (D.val q₀) hn.2
  have a:D.fn y=p*D.fn x+D.fn p*x+D.fn q:=by
    rw [e,D.add s (s.mul p₀ x₀) q₀,D.mul p₀ x₀];grind
  have k:D.fn y-M.Y x y=p*(D.fn x-M.X x y)+c*x+d:=by
    have r:=M.first e
    grind
  refine ⟨k,?_⟩
  apply M.acceleration (z:=D.fn x) (w:=D.fn p) e (by grind) k (by grind)
  rw [k,D.add s (s.add (s.mul p₀ hx) (s.mul h₁ x₀)) h₂,
    D.add s (s.mul p₀ hx) (s.mul h₁ x₀),D.mul p₀ hx,D.mul h₁ x₀]
  grind

theorem current_zero (D:Diff T) (s:Base T)
    (a:(M.current D x y).dx=0) (b:(M.current D x y).dy=0):
    (M.current D x y).ax=0 ∧ (M.current D x y).ay=0:=by
  simp only [current] at *
  rw [a,b,D.zero s]
  grind

end Motor

end
end Aperture101.Motion

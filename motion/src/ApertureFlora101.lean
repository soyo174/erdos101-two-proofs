import ApertureTable101
/- Chart polynomials and exact total-degree costs. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Glint
abbrev Chart (K:Type):=K→K→K→K→K→K
inductive Plot (n:Nat) : Chart K→Prop
  | zero : Plot n (fun _ _ _ _ _=>0)
  | mono (a:K) (i j k r u:Nat) : i+j+k+r+u<n → Plot n
      (fun x y z s t=>a*x^i*y^j*z^k*s^r*t^u)
  | sub {p q:Chart K}:Plot n p → Plot n q → Plot n (fun x y z s t=>p x y z s t-q x y z s t)

variable {f g:Chart K} {u' v':Nat}

theorem Plot.add (p:Plot n f) (q:Plot n g):Plot n (fun x y z s t=>f x y z s t+g x y z s t):=by
  simpa only [show ∀a b:K,a-(0-b)=a+b by intros;grind] using (p.sub (.sub .zero q))

theorem Plot.more (p:Plot n f) (h:n≤m):Plot m f:=by
  induction p with
  | zero=>exact .zero
  | mono a i j k l r v=>exact .mono _ _ _ _ _ _ (by omega)
  | sub _ _ u v=>exact u.sub v

theorem spread (p:Plot n f) (a:K) (i j k r u:Nat) :
    Plot (n+i+j+k+r+u) (fun x y z s t=>f x y z s t*(a*x^i*y^j*z^k*s^r*t^u)):=by
  induction p with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | mono b i₀ j₀ k₀ r₀ u₀ v=>
    have m:=Plot.mono (b*a) (i₀+i) (j₀+j) (k₀+k) (r₀+r) (u₀+u)
      (show i₀+i+(j₀+j)+(k₀+k)+(r₀+r)+(u₀+u)<n+i+j+k+r+u by omega)
    rw [show (fun x y z s t:K=>b*x^i₀*y^j₀*z^k₀*s^r₀*t^u₀*(a*x^i*y^j*z^k*s^r*t^u))=
      (fun x y z s t:K=>b*a*x^(i₀+i)*y^(j₀+j)*z^(k₀+k)*s^(r₀+r)*t^(u₀+u)) by
      funext; simp only [Semiring.pow_add];grind]
    exact m
  | @sub f g _ _ q w=>
    simp only [show ∀a b c:K,(a-b)*c=a*c-b*c by intros;grind]
    exact q.sub w

theorem Plot.mul (p:Plot n f) (q:Plot m g):
    Plot (n+m) (fun x y z s t=>f x y z s t*g x y z s t):=by
  induction q with
  | zero=>simp only [Semiring.mul_zero];exact .zero
  | mono a i j k l r v=>exact (spread p a i j k l r).more (by omega)
  | @sub f g _ _ q w=>
    simp only [show ∀a b c:K,a*(b-c)=a*b-a*c by intros;grind]
    exact q.sub w

theorem flower (a:K):Plot 1 (fun _ _ _ _ _ =>a):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one] using
    (Plot.mono a 0 0 0 0 0 (show 0<1 by omega))

theorem Plot.power (p:Plot n f) (j:Nat):
    Plot (1+j*n) (fun x y z s t=>(f x y z s t)^j):=by
  induction j with
  | zero=>simp only [Semiring.pow_zero,Nat.zero_mul,Nat.add_zero];exact flower 1
  | succ j ih=>
    simp only [Semiring.pow_succ,Nat.succ_mul,←Nat.add_assoc]
    exact ih.mul p

theorem petals (p:Plot n f) (q:Plot n g) {P:K→K→K} (j:ScreenPoly K m P):
    Plot (3+m*n) (fun x y z s t=>P (f x y z s t) (g x y z s t)):=by
  induction j with
  | zero=>exact .zero
  | mono c i j b=>
    have h:=Nat.mul_le_mul_right n (Nat.le_of_lt b)
    rw [Nat.add_mul] at h
    exact (((flower c).mul (p.power i)).mul (q.power j)).more (by omega)
  | sub _ _ u v=>exact u.sub v

theorem shootA : Plot 2 (fun (x:K) _ _ _ _ =>x):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.pow_one,Semiring.one_mul] using
    (Plot.mono (1:K) 1 0 0 0 0 (show 1<2 by omega))

theorem shootB : Plot 2 (fun (_:K) y _ _ _ =>y):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.pow_one,Semiring.one_mul] using
    (Plot.mono (1:K) 0 1 0 0 0 (show 1<2 by omega))

theorem shootC : Plot 2 (fun (_:K) _ z _ _ =>z):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.pow_one,Semiring.one_mul] using
    (Plot.mono (1:K) 0 0 1 0 0 (show 1<2 by omega))

theorem shootS : Plot 2 (fun (_:K) _ _ s _ =>s):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.pow_one,Semiring.one_mul] using
    (Plot.mono (1:K) 0 0 0 1 0 (show 1<2 by omega))

theorem shootT : Plot 2 (fun (_:K) _ _ _ t =>t):=by
  simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.pow_one,Semiring.one_mul] using
    (Plot.mono (1:K) 0 0 0 0 1 (show 1<2 by omega))

theorem Plot.height (h:Plot 2 f) :
    Plot 4 (fun x y z s t=>s*f x y z s t+t):=
  (shootS.mul h).add (shootT.more (by omega))

theorem seeds (h:Plot 2 f) {P:K→K→K} (p:ScreenPoly K n P):
    Plot (3+n*4) (fun x y z s t=>P (f x y z s t) (s*f x y z s t+t)):=
  petals (h.more (by omega)) h.height p


def spike (i:Nat) (f:ChartCoef K) : ChartCoef K
 | []=>0
 | j::l=>if j=i then f l else 0

theorem spike_lift (h:k<n) (f:ChartCoef K) (l:List K) (w:K) :
    script n (spike k f) (w::l)=script n f l*w^k:=by
  rw [script,←stripe_single h (script n f l) w]
  congr 1
  funext j
  by_cases q:j=k
  · simp [spike,q]
  rw [if_neg q]
  exact script_zero (fun _ _=>if_neg q)

theorem Plot.expand (p:Plot n f) :
    ∃c:ChartCoef K, ∀x y z s t, script n c [x,y,z,s,t]=f x y z s t:=by
  induction p with
  | zero=>exact ⟨fun _=>0,fun _ _ _ _ _=>script_zero (fun _ _=>rfl)⟩
  | mono a i j k r u h=>
    refine ⟨spike i (spike j (spike k (spike r (spike u (fun _=>a))))),?_⟩
    intro x y z s t
    rw [spike_lift (by omega),spike_lift (by omega),spike_lift (by omega),
      spike_lift (by omega),spike_lift (by omega),script]
    grind
  | sub _ _ u v=>
    obtain ⟨p,a⟩:=u
    obtain ⟨q,b⟩:=v
    exact ⟨fun i=>p i-q i,fun x y z s t=>by rw [script_sub,a,b]⟩

end
end Aperture101.Motion

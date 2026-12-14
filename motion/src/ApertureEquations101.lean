import ApertureLayersPoly101
/- Bivariate and trivariate polynomial evaluation with explicit coefficients. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {r s:K×K→K} {f g:K×K→K→K}

def row (P:Form K) (u:K×K) (z:K) := P.at3 u.1 u.2 z

def Presents (S:K→Prop) (f:K×K→K→K) := ∃P:Form K,Defined S P ∧ row P=f

theorem Presents.sub (a:Presents S f) (b:Presents S g) :
    Presents S (fun u z=>f u z-g u z) := by
  obtain ⟨P,p,rfl⟩:=a
  obtain ⟨Q,q,rfl⟩:=b
  exact ⟨_,p.sub q,rfl⟩

theorem Presents.mul (a:Presents S f) (b:Presents S g) :
    Presents S (fun u z=>f u z*g u z) := by
  obtain ⟨P,p,rfl⟩:=a
  obtain ⟨Q,q,rfl⟩:=b
  exact ⟨_,p.mul q,rfl⟩

theorem Presents.change (a:Presents S f) (h:∀u z,f u z=g u z) : Presents S g := by
  rw [←show f=g by funext;apply h];exact a

theorem Presents.lit (a:S x) : Presents S (fun _ _=>x) := ⟨_,.lit a,rfl⟩

theorem Presents.add (a:Presents S f) (b:Presents S g) (s:Base S) :
    Presents S (fun u z=>f u z+g u z) :=
  (a.sub ((Presents.lit s.zero).sub b)).change (by intros;grind)

theorem Presents.power (a:Presents S f) (s:Base S) (j:Nat) :
    Presents S (fun u z=>f u z^j) := by
  induction j with
  | zero=>simp only [Semiring.pow_zero];exact .lit s.one
  | succ j ih=>simp only [Semiring.pow_succ];exact ih.mul a

theorem Presents.argx : Presents S (fun u _=>u.1) := ⟨_,.var .x,rfl⟩
theorem Presents.argy : Presents S (fun u _=>u.2) := ⟨_,.var .y,rfl⟩
theorem Presents.argz : Presents S (fun _ z=>z) := ⟨_,.var .z,rfl⟩

theorem Presents.bind (h:Defined S P) (a:Presents S f) (b:Presents S g)
    {k:K×K→K→K} (c:Presents S k) :
    Presents S (fun u z=>P.at3 (f u z) (g u z) (k u z)) := by
  induction P with
  | lit x=>exact .lit h
  | var i=>cases i;exact a;exact b;exact c
  | sub p q ih jh=>
    have h':Defined S p ∧ Defined S q:=h
    exact (ih h'.1).sub (jh h'.2)
  | mul p q ih jh=>
    have h':Defined S p ∧ Defined S q:=h
    exact (ih h'.1).mul (jh h'.2)

theorem Coeff.presents (h:Coeff S r) : Presents S (fun u _=>r u) := by
  induction h with
  | lit s=>exact .lit s
  | fst=>exact .argx
  | snd=>exact .argy
  | sub _ _ p q=>exact p.sub q
  | mul _ _ p q=>exact p.mul q

theorem Degree.presents (h:Degree (Coeff S) n f) (s:Base S) : Presents S f := by
  induction h with
  | zero=>exact .lit s.zero
  | @pow r j a _=>exact a.presents.mul (Presents.argz.power s j)
  | sub _ _ p q=>exact p.sub q

theorem Defined.poly (h:Defined S P) (s:Base S) : Series (Coeff S) (row P) := by
  induction P with
  | lit x=>exact Series.const (Coeff.lit h)
  | var i=>
    cases i
    · exact Series.const Coeff.fst
    · exact Series.const Coeff.snd
    · exact Series.variableZ (coeff s)
  | sub p q ih jh=>
    have h':Defined S p ∧ Defined S q:=h
    exact (ih h'.1).sub (jh h'.2)
  | mul p q ih jh=>
    have h':Defined S p ∧ Defined S q:=h
    exact (ih h'.1).mul (jh h'.2) (coeff s)

theorem Presents.poly (h:Presents S f) (s:Base S) : Series (Coeff S) f := by
  obtain ⟨_,p,rfl⟩:=h
  exact p.poly s
end
end Aperture101.Sundial

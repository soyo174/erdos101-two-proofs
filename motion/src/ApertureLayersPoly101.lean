import ApertureTowerPoly101
/- Bivariate coefficients and the exact vanishing ideal of a free pair. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {B:(I→K)→Prop} {f g : I→K→K} {r s : I→K}

def Series (B:(I→K)→Prop) (f:I→K→K) := ∃n,Degree B n f

theorem Series.const (p:B r) : Series B (fun u _=>r u) := ⟨_,.const p⟩
theorem Series.variableZ (o:RingOf B) : Series B (fun _ z=>z) := ⟨_,.variableZ o⟩

theorem Series.sub (h:Series B f) (w:Series B g) : Series B (fun u z=>f u z-g u z) := by
  obtain ⟨n,p⟩:=h
  obtain ⟨m,q⟩:=w
  exact ⟨n+m,.sub (p.more (by omega)) (q.more (by omega))⟩

theorem Series.mul (h:Series B f) (w:Series B g) (o:RingOf B) : Series B (fun u z=>f u z*g u z) := by
  obtain ⟨n,p⟩:=h
  obtain ⟨m,q⟩:=w
  exact ⟨_,p.mul q o⟩

def Scalars (S:K→Prop) (f:Unit→K) := S (f ())
def Unary (S:K→Prop) (f:K→K) := Series (Scalars S) (fun _=>f)

theorem scalars (s:Base S) : RingOf (Scalars S) :=
  ⟨s.zero,s.one,fun {_ _} p q=>s.sub p q,fun {_ _} p q=>s.mul p q⟩

theorem Unary.const (c:S x) : Unary S (fun _=>x) :=
  Series.const (r:=fun _=>x) (B:=Scalars S) c

theorem Unary.variableZ (s:Base S) : Unary S (fun z=>z) := Series.variableZ (scalars s)

theorem unary (s:Base S) : RingOf (Unary S) :=
  ⟨Unary.const s.zero,Unary.const s.one,
   fun {_ _} p q=>Series.sub p q,fun {_ _} p q=>Series.mul p q (scalars s)⟩

theorem Unary.rigid {f:K→K} (h:Unary S f) (s:Base S) (w:¬Dep S x) (z:f x=0) :
    ∀u,f u=0 := by
  obtain ⟨n,l⟩:=h
  exact l.rigid (scalars s) s (t:=()) (fun _ a=>a) (fun _ _ a v=>by cases v;exact a) w z ()

theorem Unary.value {f:K→K} (h:Unary S f) (x:K) : Gen S [x] (f x) := by
  obtain ⟨n,l⟩:=h
  have p:=l.span (S:=S) (t:=()) (fun _ a=>a) x
  apply Drift.flat (Gen.base S [x]) _ p (Gen.sub S [x])
  intro v e
  obtain ⟨j,w,rfl⟩:=powers_in.mp e
  clear w e
  induction j with
  | zero=>rw [Semiring.pow_zero];exact (Gen.base _ _).one
  | succ j ih=>
    rw [Semiring.pow_succ]
    exact (Gen.base _ _).mul ih (Gen.has S (by simp))

inductive Coeff (S:K→Prop) : (K×K→K)→Prop
  | lit {c:K} : S c → Coeff S (fun _=>c)
  | fst : Coeff S Prod.fst
  | snd : Coeff S Prod.snd
  | sub {r s:K×K→K} : Coeff S r → Coeff S s → Coeff S (fun u=>r u-s u)
  | mul {r s:K×K→K} : Coeff S r → Coeff S s → Coeff S (fun u=>r u*s u)

theorem coeff (s:Base S) : RingOf (Coeff S) :=
  ⟨.lit s.zero,.lit s.one,fun {_ _}=>Coeff.sub,fun {_ _}=>Coeff.mul⟩

theorem Coeff.series {r:K×K→K} (h:Coeff S r) (s:Base S) :
    Series (Unary S) (fun a b=>r (a,b)) := by
  induction h with
  | lit p=>exact Series.const (Unary.const p)
  | fst=>exact Series.const (Unary.variableZ s)
  | snd=>exact Series.variableZ (unary s)
  | sub _ _ p q=>exact p.sub q
  | mul _ _ p q=>exact p.mul q (unary s)

theorem Coeff.rigid {r:K×K→K} (h:Coeff S r) (s:Base S) (w:Free S [x,y]) (z:r (x,y)=0) :
    ∀v,r v=0 := by
  obtain ⟨n,l⟩:=h.series s
  cases w with
  | cons u t =>
    cases t with
    | cons a b =>
      have k:=l.rigid (unary s) (Gen.base S [x]) (t:=x)
        (fun _ p=>p.value x) (fun _ p=>p.rigid s u) a z
      exact fun v=>k v.1 v.2
end
end Aperture101.Sundial

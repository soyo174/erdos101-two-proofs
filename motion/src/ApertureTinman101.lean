import ApertureBream101
/- A linearly moving quadruple which keeps its cross-ratio has affine velocities. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Pendulum (cross ratio)
variable {Z U₀:Role→K} {ε:K}

theorem scales (h:D z=0) (q:z*x=y):z*D x=D y:=by
  rw [←q,D.mul,h]
  grind

theorem charge {s t:K} (h:D z=0) (q:z*(x*y)=u*v)
    (a:D x=i*x) (b:D y=j*y) (c:D u=s*u) (d:D v=t*v)
    (n:u≠0) (m:v≠0):i+j=s+t:=by
  have l:=scales h q
  rw [D.mul,D.mul,a,b,c,d] at l
  have k:(i+j)*(u*v)=(s+t)*(u*v):=by
    calc
      _=(i+j)*(z*(x*y)):=by rw [q]
      _=z*(i*x*y+x*(j*y)):=by grind
      _=(s+t)*(u*v):=by rw [l];grind
  have f:u*v≠0:=by grind
  grind

theorem debit {s t:K} (h:D z=0) (q:z*(x*y)=u*v)
    (a:D x=i*x) (b:D y=j*y) (c:D u=s*u) (d:D v=t*v)
    (A:D (D x)=0) (B:D (D y)=0) (C:D (D u)=0) (E:D (D v)=0)
    (n:u≠0) (m:v≠0) (r:(2:K)≠0):i*j=s*t:=by
  have l:=scales h (scales h q)
  simp only [D.mul,D.add,A,B,C,E] at l
  rw [a,b,c,d] at l
  have k:(i*j)*(2*(u*v))=(s*t)*(2*(u*v)):=by
    calc
      _=(i*j)*(2*(z*(x*y))):=by rw [q]
      _=z*(0*y+i*x*(j*y)+(i*x*(j*y)+x*0)):=by grind
      _=(s*t)*(2*(u*v)):=by rw [l];grind
  have f:2*(u*v)≠0:=by grind
  grind

def speed (Z:Role→K) (D:Pen K) (i j:Role):K:=D (Z i-Z j)*(Z i-Z j)⁻¹

theorem velocity (r:∀i j:Role,i≠j→Z i≠Z j) (h:p≠q):
    D (Z p-Z q)=speed Z D p q*(Z p-Z q):=by
  have :=Field.mul_inv_cancel (show Z p-Z q≠0 from by have :=r _ _ h;grind)
  unfold speed
  grind

theorem couple (ch:Unramified K) (r:∀i j:Role,i≠j→Z i≠Z j)
    (u:∀i,D (D (Z i))=0) (h:D (Pendulum.cross Z)=0):
    (speed Z D .A .D=speed Z D .B .D ∧ speed Z D .B .C=speed Z D .A .C) ∨
    (speed Z D .A .D=speed Z D .A .C ∧ speed Z D .B .C=speed Z D .B .D):=by
  have ad:Role.A≠Role.D:=by intro j;cases j
  have ac:Role.A≠Role.C:=by intro j;cases j
  have bd:Role.B≠Role.D:=by intro j;cases j
  have bc:Role.B≠Role.C:=by intro j;cases j
  have n:Z .A-Z .D≠0:=by have :=r _ _ ad;grind
  have m:Z .B-Z .C≠0:=by have :=r _ _ bc;grind
  have q:Pendulum.cross Z*((Z .B-Z .D)*(Z .A-Z .C))=(Z .A-Z .D)*(Z .B-Z .C):=by
    have a:=Field.mul_inv_cancel (show Z .B-Z .D≠0 by have :=r _ _ bd;grind)
    have b:=Field.mul_inv_cancel (show Z .A-Z .C≠0 by have :=r _ _ ac;grind)
    unfold Pendulum.cross Pendulum.ratio
    calc
      _=((Z .A-Z .D)*(Z .B-Z .C))*((Z .B-Z .D)*(Z .B-Z .D)⁻¹)*((Z .A-Z .C)*(Z .A-Z .C)⁻¹):=by grind
      _=_:=by rw [a,b];grind
  have g (i j:Role):D (D (Z i-Z j))=0:=by rw [D.sub,D.sub,u,u];grind
  have f:=charge h q (velocity r bd) (velocity r ac) (velocity r ad) (velocity r bc) n m
  have t:=debit h q (velocity r bd) (velocity r ac) (velocity r ad) (velocity r bc)
    (g _ _) (g _ _) (g _ _) (g _ _) n m (by have k:=ch 2 (by decide);rwa [←Semiring.ofNat_eq_natCast] at k)
  have e:(speed Z D .A .D-speed Z D .B .D)*(speed Z D .A .D-speed Z D .A .C)=0:=by grind
  grind


theorem affine_rates (ch:Unramified K) (r:∀i j:Role,i≠j→Z i≠Z j)
    (u:∀i,D (D (Z i))=0) (h:D (Pendulum.cross Z)=0):
    ∃a b:K,∀i:Role,D (Z i)=a*Z i+b:=by
  have ab:Role.A≠Role.B:=by intro j;cases j
  have ad:Role.A≠Role.D:=by intro j;cases j
  have ac:Role.A≠Role.C:=by intro j;cases j
  have bd:Role.B≠Role.D:=by intro j;cases j
  have bc:Role.B≠Role.C:=by intro j;cases j
  have cd:Role.C≠Role.D:=by intro j;cases j
  have a:=velocity (D:=D) r ad
  have b:=velocity (D:=D) r ac
  have c:=velocity (D:=D) r bd
  have d:=velocity (D:=D) r bc
  rw [D.sub] at a b c d
  have l:=r _ _ ab
  have m:=r _ _ cd
  have corner:=couple ch r u h
  refine ⟨speed Z D .A .D,D (Z .D)-speed Z D .A .D*Z .D,fun i=>?_⟩
  clear ch r u h
  rcases corner with ⟨p,q⟩|⟨p,q⟩
  · rw [← p] at c
    rw [← q] at b
    have q' : speed Z D .A .D * (Z .A-Z .B) = speed Z D .B .C * (Z .A-Z .B) := by grind only
    have k : speed Z D .A .D = speed Z D .B .C := by clear a b c d p q m;grind
    rw [← k] at b
    cases i <;> grind only
  · rw [← p] at b
    rw [← q] at c
    have q' : speed Z D .A .D * (Z .C-Z .D) = speed Z D .B .C * (Z .C-Z .D) := by grind only
    have k : speed Z D .A .D = speed Z D .B .C := by clear a b c d p q l;grind
    rw [← k] at c
    cases i <;> grind only

end Parallel

end
end Aperture101.Motion

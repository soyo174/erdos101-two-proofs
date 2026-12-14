import MeadowSpace101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


/-- A finite polynomial span in one extra coordinate. -/
inductive Part (xs:List (E→K)) (y:E→K) (n b:Nat) : (E→K)→Prop
  | term {j:Nat} {f:E→K} : j<b→Crop xs n f→Part xs y n b (fun i=>f i*y i^j)
  | sub {f g:E→K} : Part xs y n b f → Part xs y n b g → Part xs y n b (fun i=>f i-g i)

variable {y:E→K}

theorem Part.add (h:Part xs y n b f) (q:Part xs y n b g):Part xs y n b (fun i=>f i+g i):=by
  have z:=h.sub ((q.sub q).sub q)
  rw [show (fun i=>f i+g i)=(fun i=>f i-((g i-g i)-g i)) by funext;grind]
  exact z

theorem Part.neg (h:Part xs y n b f):Part xs y n b (fun i=>0-f i):=by
  rw [show (fun i=>0-f i)=(fun i=>(f i-f i)-f i) by funext;grind]
  exact (h.sub h).sub h

theorem Part.first (p:0<b) (h:Crop xs n f):Part xs y n b f:=by
  simpa only [Semiring.pow_zero,Semiring.mul_one] using Part.term (y:=y) p h

theorem Part.widen (h:Part xs y n b f) (l:n≤m) (a:b≤k):Part xs y m k f:=by
  induction h with
  | term p c=>exact .term (Nat.lt_of_lt_of_le p a) (c.more l)
  | sub _ _ g h=>exact g.sub h

theorem Part.times (h:Part xs y n b f) (a:Crop xs m g):
    Part xs y (n+m) b (fun i=>f i*g i):=by
  induction h with
  | @term j f p u=>
    rw [show (fun i=>f i*y i^j*g i)=(fun i=>f i*g i*y i^j) by funext;grind]
    exact .term p (u.prod a)
  | @sub f g' _ _ u v=>
    rw [show (fun i=>(f i-g' i)*g i)=(fun i=>f i*g i-g' i*g i) by funext;grind]
    exact u.sub v

theorem Part.next (h:Part xs y n b f):Part xs y n (b+1) (fun i=>f i*y i):=by
  induction h with
  | @term j f p u=>
    simpa only [Semiring.pow_succ,Semiring.mul_assoc] using
      Part.term (y:=y) (Nat.succ_lt_succ p) u
  | @sub f g _ _ u v=>
    rw [show (fun i=>(f i-g i)*y i)=(fun i=>f i*y i-g i*y i) by funext;grind]
    exact u.sub v

theorem Crop.unfoldOne (h:Crop (y::xs) n f):Part xs y n (n+1) f:=by
  induction h with
  | lit c=>exact .first (by omega) (.lit _)
  | @step n f g _ a ih=>
    rcases List.mem_cons.mp a with rfl | a
    · exact ih.next.widen (by omega) (by omega)
    exact (ih.times (Crop.coord a)).widen (by omega) (by omega)
  | sub _ _ g h=>exact g.sub h
  | more _ a ih=>exact ih.widen a (by omega)

theorem Part.reduce (h:Part xs y n b f) (c:Crop xs d u)
    (a:Part xs y d b (fun i=>u i*y i^b)):
    Part xs y (n+d) b (fun i=>f i*y i*u i):=by
  induction h with
  | @term j g p m=>
    by_cases e:j+1=b
    · rw [show (fun i=>g i*y i^j*y i*u i)=(fun i=>u i*y i^b*g i) by
        funext i;rw [←e,Semiring.pow_succ];grind,Nat.add_comm]
      exact a.times m
    rw [show (fun i=>g i*y i^j*y i*u i)=(fun i=>g i*u i*y i^(j+1)) by
      funext i; rw [Semiring.pow_succ];grind]
    exact .term (by omega) (m.prod c)
  | @sub f g _ _ p q=>
    rw [show (fun i=>(f i-g i)*y i*u i)=(fun i=>f i*y i*u i-g i*y i*u i) by funext;grind]
    exact p.sub q

theorem Crop.foldOne (h:Crop (y::xs) n f) (p:0<b) (c:Crop xs d u)
    (a:Part xs y d b (fun i=>u i*y i^b)):
    Part xs y (n*(d+1)) b (fun i=>f i*u i^n):=by
  induction h with
  | lit a=>simp only [Semiring.pow_zero,Semiring.mul_one];exact Part.first p (Crop.const _)
  | @step n f g _ q ih=>
    rw [Nat.succ_mul,show (fun i=>f i*g i*u i^(n+1))=(fun i=>f i*u i^n*g i*u i) by
      funext i;rw [Semiring.pow_succ];grind]
    rcases List.mem_cons.mp q with rfl|q
    · exact (ih.reduce c a).widen (by omega) (by omega)
    exact ((ih.times (Crop.coord q)).times c).widen (by omega) (by omega)
  | @sub n f g _ _ j k=>
    rw [show (fun i=>(f i-g i)*u i^n)=(fun i=>f i*u i^n-g i*u i^n) by funext;grind]
    exact j.sub k
  | @more n m f _ q ih=>
    rw [show (fun i=>f i*u i^m)=(fun i=>f i*u i^n*u i^(m-n)) by
      funext i;rw [Semiring.mul_assoc,←Semiring.pow_add,Nat.add_sub_of_le q]]
    apply (ih.times (c.pow (m-n))).widen _ (Nat.le_refl _)
    have l:=Nat.mul_le_mul_right d q
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one];omega

end
end Array101.Meadow
#print axioms Array101.Meadow.Crop.foldOne
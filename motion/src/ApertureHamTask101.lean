import ApertureLoop101
/- Finite simultaneous bisection, allowing zeros of the common linear form. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable [LT K]
def Fair (u:V→Fin (N+1)→K) (s:List (List V)) (c:Fin (N+1)→K):Prop:=
  (∃i,c i≠0) ∧ ∀t∈s,2*count t (fun i=>0<dot c (u i))≤t.length ∧
    2*count t (fun i=>dot c (u i)<0)≤t.length

def Ham (V K:Type) [Field K] [LT K]:Prop:=
  ∀{N:Nat},∀s:List (List V),s.length≤N→∀u:V→Fin (N+1)→K,∃c,Fair u s c
end Borsuk

end
end Aperture101.Motion

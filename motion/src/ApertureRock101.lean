import ApertureMargin101
/- Nonvanishing on the open complement of a single base line. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem two (h:Active n 2 f) (e:u≠0 ∨ v≠0 ∨ w≠0):
    ∃s t:K,script n f [s,t]≠0 ∧ w-s*v+t*u≠0:=by
  obtain ⟨j,l,a⟩:=h
  obtain ⟨i,hi,ls,il,rfl⟩:=in_ilist.mp l
  obtain ⟨k,hk,t,it,rfl⟩:=in_ilist.mp il
  rw [List.mem_singleton.mp it] at a
  by_cases h:v=0
  · obtain ⟨t,nt,ne⟩:=stripe_open (co:=fun r=>f [i,r]) hk a (v:=w) (c:=u) (by grind)
    obtain ⟨s,ns⟩:=nonzero_stripe (c₀:=fun i=>stripe n (fun r=>f [i,r]) t) hi nt
    exact ⟨s,t,ns,by grind⟩
  obtain ⟨t,nt⟩:=nonzero_stripe (c₀:=fun r=>f [i,r]) hk a
  obtain ⟨s,ns,ne⟩:=stripe_open (co:=fun i=>stripe n (fun r=>f [i,r]) t) hi nt
    (v:=w+t*u) (c:=-v) (by grind)
  exact ⟨s,t,ns,by grind⟩

theorem side (h:Active n (k+2) f) (e:u≠0 ∨ v≠0 ∨ w≠0):
    ∃l:List K,l.length=k ∧ ∃s t:K,script n f (l++[s,t])≠0 ∧ w-s*v+t*u≠0:=by
  induction k generalizing f with
  | zero => exact ⟨[],rfl,two h e⟩
  | succ k ih =>
    obtain ⟨j,l,a⟩:=h
    obtain ⟨i,hi,ls,il,rfl⟩:=in_ilist.mp l
    obtain ⟨q,t,s,r,ns,ne⟩:=ih (f:=fun j=>f (i::j)) ⟨ls,il,a⟩
    obtain ⟨x,nx⟩:=nonzero_stripe (c₀:=fun i=>script n (fun j=>f (i::j)) (q++[s,r])) hi ns
    exact ⟨x::q,by simp only [List.length_cons,t],s,r,nx,ne⟩

theorem awake (h:Active n 7 f) (e:u≠0 ∨ v≠0 ∨ w≠0):
    ∃a b c d z s t:K,script n f [a,b,c,d,z,s,t]≠0 ∧ w-s*v+t*u≠0:=by
  obtain ⟨l,hl,q⟩:=side (k:=5) h e
  match l with
  | [a,b,c,d,z] => exact ⟨a,b,c,d,z,q⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hl

end Mast

end
end Aperture101.Motion

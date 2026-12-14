import ApertureBeaconRoot101
/- Transfer of all compatible motions unrolled on a fixed finite incidence pattern, with no regularity assumptions. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

variable {XX YY ZZ UU VV:Nat→V→K} {WW SS:Nat→Quad V→K×K}
open Array101.Reed (compatible)


theorem role_all {q:Nat→Role→Prop} (f:∀i,free.p (fun n=>q n i)):
    free.p (fun n=>∀i,q n i):=by
  exact free.more (every Dial.roster q (fun i _=>f i)) (fun _ b i=>b i (Dial.all_names i))

omit [Field K] in
theorem columns (a:I→Cloud free K):∃f:Nat→I→K,lift free f=a:=by
  have r:∀i,∃f:Nat→K,mk free f=a i:=fun i=>Quotient.exists_rep (a i)
  exact ⟨fun n i=>choose (r i) n,funext (fun i=>choose_spec (r i))⟩

omit [Field K] in
theorem pairs (a:I→Cloud free K×Cloud free K):∃f:Nat→I→K×K,lift₂ free f=a:=by
  obtain ⟨u,v⟩:=columns (fun i=>(a i).1)
  obtain ⟨w,z⟩:=columns (fun i=>(a i).2)
  refine ⟨fun n i=>(u n i,w n i),?_⟩
  funext i
  exact Prod.ext (congrFun v i) (congrFun z i)

theorem safe (a:I→Cloud free K) (h:∀i,a i≠0):
    ∃f:Nat→I→K,(∀n i,f n i≠0) ∧ lift free f=a:=by
  obtain ⟨u,rfl⟩:=columns a
  refine ⟨fun n i=>if u n i=0 then 1 else u n i,by intro n i;dsimp;split <;>grind,?_⟩
  funext i
  exact (agree_iff ..).mpr (free.more ((diff_iff free (fun n=>u n i) (fun _=>0)).mp (h i))
    (fun n p=>if_neg p))

theorem lift_scalar (h:free.p (fun n=>Scalar t (XX n) (ZZ n))):
    Scalar t (lift free XX) (lift free ZZ):=by
  obtain ⟨u,p⟩:=free.get (fun _:Quad V=>(0:K)) _ h
  obtain ⟨v,q⟩:=free.get (fun _:Quad V=>(0:K)) _ p
  refine ⟨lift free u,lift free v,?_⟩
  intro e m i
  exact (agree_iff _ (fun n=>ZZ n (name i e))
    (fun n=>u n e*XX n (name i e)+v n e)).mpr (free.more q (fun n b=>b _ m i))

theorem lift_full (h:free.p (fun n=>Full t (XX n) (YY n) (WW n))):
    Full t (lift free XX) (lift free YY) (lift₂ free WW):=by
  rintro ⟨u,v⟩ ⟨S,j⟩
  obtain ⟨a,rfl⟩:=columns u
  obtain ⟨b,rfl⟩:=columns v
  obtain ⟨D,rfl⟩:=pairs S
  have c:free.p (fun n=>compatible t (XX n) (a n) (b n) (WW n) (D n)):=by
    apply every t
    intro e m
    apply role_all
    intro i
    exact (agree_iff free (fun n=>b n (name i e)-(WW n e).1*a n (name i e))
      (fun n=>(D n e).1*XX n (name i e)+(D n e).2)).mp (j _ m i)
  obtain ⟨z,g⟩:=free.get (fun _:V=>(0:K))
    (fun n z=>Rep t (XX n) (XX n) (YY n) ⟨a n,b n⟩ z)
    (free.more (free.both c h) (fun n p=>p.2 _ ⟨D n,p.1⟩))
  exact ⟨lift free z,lift_scalar (XX:=XX) (ZZ:=z) (free.more g (fun _ h=>h.1)),
    lift_scalar (XX:=XX) (ZZ:=fun n i=>a n i-XX n i*z n i)
      (free.more g (fun _ h=>h.2.1)),
    lift_scalar (XX:=XX) (ZZ:=fun n i=>b n i-YY n i*z n i)
      (free.more g (fun _ h=>h.2.2))⟩

theorem universal (ch:Unramified K) (g:free.p (fun n=>Shines t (XX n) (YY n) (WW n)))
    (h:free.p (fun n=>Full t (XX n) (YY n) (WW n))):
    ∃Z:Nat→V→K,(∀n i,Z n i≠0) ∧ Tagged t (lift free XX) (lift free Z) (Algebraic (Cloud free K)):=by
  obtain ⟨d,u⟩:=algebraic (ch.cloud free) (on_row g) (lift_full h)
  obtain ⟨a,b,rfl⟩:=safe d u.1
  exact ⟨_,b,u⟩

end Beacon
end
end Aperture101.Motion

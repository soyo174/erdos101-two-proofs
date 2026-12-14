import ApertureBeaconGauge101
/- An algebraic element of the ultrapower over its prime field is a constant algebraic element, not a drifting equation. -/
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

theorem shifted (h:Span S (powers x n) y):Span S (powers x (n+1)) (x*y):=by
  induction h with
  | zero=>rw [Semiring.mul_zero];exact .zero
  | use h=>
    obtain ⟨j,g,rfl⟩:=powers_in.mp h
    exact .use (powers_in.mpr ⟨j+1,by omega,by rw [Semiring.pow_succ];grind⟩)
  | @sub z w _ _ g h=>rw [show x*(z-w)=x*z-x*w by grind];exact .sub g h
  | @smul z w p _ h=>rw [show x*(w*z)=w*(x*z) by grind];exact .smul p h

theorem mono_span (h:∀i∈l,S i) (x:K):Span S (powers x l.length) (x^l.length-monic l x):=by
  induction l with
  | nil=>
    rw [List.length_nil,monic,Semiring.pow_zero,show (1:K)-1=0 by grind]
    exact .zero
  | cons a l ih=>
    have s:=shifted (ih (fun i m=>h i (List.mem_cons_of_mem _ m)))
    have b:Span S (powers x (l.length+1)) 1:=
      .use (powers_in.mpr ⟨0,by omega,by rw [Semiring.pow_zero]⟩)
    have q:=Span.smul (h _ (List.Mem.head _)) b
    rw [List.length_cons,monic,Semiring.pow_succ,
      show x^l.length*x-(x*monic l x-a)=x*(x^l.length-monic l x)-(0-a*1) by grind]
    exact .sub s (.sub .zero q)

theorem root_dep (h:∀i∈l,S i) (q:monic l x=0):Dep S x:=by
  have b:=mono_span h x
  rw [q,show x^l.length-0=x^l.length by grind] at b
  exact ⟨_,b⟩

theorem include_ground (b:Base S):Below (Ground K) S:=
  Gen.into b (by intro i h;exact False.elim h) (by simp)

theorem from_sky {h:List (Cloud A K)} (q:∀i∈h,Ground (Cloud A K) i):
    ∃l:List K,(∀i∈l,Ground K i) ∧ h=l.map (embed A):=by
  induction h with
  | nil=>exact ⟨[],by simp,rfl⟩
  | cons d h ih=>
    obtain ⟨x,v,rfl⟩:=include_ground (Germ.floor A (Ground K) (Gen.base _ _)) (q d (by simp))
    obtain ⟨l,w,rfl⟩:=ih (fun i m=>q i (List.mem_cons_of_mem _ m))
    exact ⟨x::l,fun i m=>by rcases List.mem_cons.mp m with rfl|e;exact v;exact w i e,rfl⟩

theorem lift_monic (A:Ultra) (l:List K) (w:Nat→K):
    monic (l.map (embed A)) (mk A w)=mk A (fun n=>monic l (w n)):=by
  induction l with
  | nil=>rfl
  | cons d l ih=>rw [List.map_cons,monic,ih];rfl

theorem grounded {w:Nat→K} (h:Algebraic (Cloud A K) (mk A w)):
    ∃x,Algebraic K x ∧ A.p (fun n=>w n=x):=by
  obtain ⟨m,u⟩:=h
  obtain ⟨f,k,b⟩:=represent (Gen.base _ _) u
  obtain ⟨l,r,rfl⟩:=from_sky k
  rw [lift_monic,show mk A w^m-mk A w^m=0 by grind] at b
  have q:=(agree_iff A (fun n=>monic l (w n)) (fun _=>0)).mp b
  obtain ⟨s,_,p⟩:=root_list l
  obtain ⟨x,_,g⟩:=A.some s (fun n x=>w n=x)
    (A.more q (fun n e=>⟨w n,p _ e,rfl⟩))
  obtain ⟨n,i,j⟩:=Ultra.exists_at (A.both g q)
  exact ⟨x,root_dep r (by rw [←i];exact j),g⟩

theorem in_library (ch:Unramified K) (h:Library S) (q:Algebraic K x):S x:=by
  have t:=Know.of_dep ch (Gen.base _ _) q
  apply h.2.1
  exact Know.dep ch h.1 (fun D m=>t D (m.nest (include_ground h.1)))

end Beacon
end
end Aperture101.Motion

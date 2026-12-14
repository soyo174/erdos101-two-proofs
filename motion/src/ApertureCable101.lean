import ApertureFanout101
/- Transport dependence to any resampling via one witnessed equality, preserving moving board coefficients. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

variable {τ σ:Nat→Nat} {L M:List (Nat→K)} {g h:Nat→K} {z₀:Cloud A K}

def rest (u:Nat→K) (σ:Nat→Nat) :Nat→K:=fun n=>u (σ n)

def fiber (A:Ultra) (τ:Nat→Nat) (v:Cloud A K):Prop:=
  ∃f:Nat→K,mk A (rest f τ)=v

theorem ground (A:Ultra) (τ:Nat→Nat):Base (fiber (K:=K) A τ) where
  zero:=⟨fun _=>0,rfl⟩
  one:=⟨fun _=>1,rfl⟩
  sub:=by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨fun n=>f n-g n,rfl⟩
  mul:=by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨fun n=>f n*g n,rfl⟩
  inv:=by rintro _ ⟨f,rfl⟩ _;exact ⟨fun n=>(f n)⁻¹,rfl⟩

def pull (A:Ultra) (σ:Nat→Nat) (f:Nat→K):Cloud A K:=mk A (rest f σ)

def home (A:Ultra) (τ σ:Nat→Nat) (L:List (Nat→K)):Cloud A K→Prop:=
  Gen (fiber A (fun n=>τ (σ n))) (L.map (pull A σ))

def easy (A:Ultra) (τ:Nat→Nat) (L:List (Nat→K)) (z:Cloud A K):Prop:=
  ∃f:Nat→K,mk A f=z ∧ ∀(B:Ultra)(σ:Nat→Nat),home B τ σ L (pull B σ f)

theorem easy_base (A:Ultra) (τ:Nat→Nat) (L:List (Nat→K)): Base (easy A τ L) where
  zero:=⟨fun _=>0,rfl,fun _ _=>(Gen.base _ _).zero⟩
  one:=⟨fun _=>1,rfl,fun _ _=>(Gen.base _ _).one⟩
  sub:=by
    rintro _ _ ⟨f,rfl,r⟩ ⟨g,rfl,t⟩
    exact ⟨fun n=>f n-g n,rfl,fun _ _=>(Gen.base _ _).sub (r _ _) (t _ _)⟩
  mul:=by
    rintro _ _ ⟨f,rfl,r⟩ ⟨g,rfl,t⟩
    exact ⟨fun n=>f n*g n,rfl,fun _ _=>(Gen.base _ _).mul (r _ _) (t _ _)⟩
  inv:=by
    rintro _ ⟨f,rfl,r⟩ _
    refine ⟨fun n=>(f n)⁻¹,rfl,?_⟩
    intro B σ
    change home B τ σ L (pull B σ f)⁻¹
    by_cases m:pull B σ f=0
    · rw [m,Field.inv_zero];exact (Gen.base _ _).zero
    exact (Gen.base _ _).inv (r B σ) m

theorem easy_cover : Below (home A τ id L) (easy A τ L):=by
  apply Gen.into (easy_base _ _ _)
  · rintro _ ⟨f,rfl⟩
    exact ⟨rest f τ,rfl,fun B σ=>Gen.sub _ _ ⟨f,rfl⟩⟩
  intro x h
  obtain ⟨f,m,rfl⟩:=List.mem_map.mp h
  exact ⟨f,rfl,fun B σ=>Gen.has _ (List.mem_map_of_mem m)⟩

theorem sample_span (h:Span (home A τ id L) (powers (mk A g) m) z₀):
    ∃f:Nat→K,mk A f=z₀ ∧ ∀(B:Ultra)(σ:Nat→Nat),
      Span (home B τ σ L) (powers (pull B σ g) m) (pull B σ f):=by
  induction h with
  | zero=>exact ⟨fun _=>0,rfl,fun _ _=>.zero⟩
  | use m=>
    obtain ⟨i,lt,rfl⟩:=powers_in.mp m
    exact ⟨fun n=>(g n)^i,rfl,fun _ _=>.use (powers_in.mpr ⟨i,lt,rfl⟩)⟩
  | sub _ _ a b=>
    obtain ⟨f,rfl,v⟩:=a
    obtain ⟨q,rfl,w⟩:=b
    exact ⟨fun n=>f n-q n,rfl,fun _ _=>.sub (v _ _) (w _ _)⟩
  | smul c _ a=>
    obtain ⟨f,rfl,v⟩:=easy_cover c
    obtain ⟨q,rfl,w⟩:=a
    exact ⟨fun n=>f n*q n,rfl,fun _ _=>.smul (v _ _) (w _ _)⟩

def Cert (A:Ultra) (R:Ultra→(Nat→Nat)→Prop):Prop:=
  ∃P:Nat→Prop,A.p P ∧ ∀(B:Ultra)(σ:Nat→Nat),B.p (fun n=>P (σ n))→R B σ

theorem relay (u:Dep (home A τ id L) (mk A g)):
    Cert A (fun B σ=>Dep (home B τ σ L) (pull B σ g)):=by
  obtain ⟨m,u⟩:=u
  obtain ⟨f,k,z⟩:=sample_span u
  refine ⟨fun n=>f n=(g n)^m,(agree_iff _ _ _).mp k,?_⟩
  intro B σ w
  have r:pull B σ f=(pull B σ g)^m:=(agree_iff B (rest f σ) (fun n=>(g (σ n))^m)).mpr w
  exact ⟨m,r▸z B σ⟩

theorem Cert.all {I:Type} (l:List I) {R:I→Ultra→(Nat→Nat)→Prop}
    (h:∀i∈l,Cert A (R i)):Cert A (fun B σ=>∀i∈l,R i B σ):=by
  induction l with
  | nil=>exact ⟨fun _=>True,A.all (fun _=>trivial),by simp⟩
  | cons x l ih=>
    obtain ⟨P,a,p⟩:=h x (by simp)
    obtain ⟨Q,b,q⟩:=ih (fun i t=>h _ (List.mem_cons_of_mem x t))
    refine ⟨fun n=>P n∧Q n,A.both a b,?_⟩
    intro B σ u i m
    rcases List.mem_cons.mp m with rfl|m
    · exact p B σ (B.more u (fun _ h=>h.1))
    exact q B σ (B.more u (fun _ h=>h.2)) _ m

end Census

end
end Aperture101.Motion

import ApertureCable101
/- A finite, uniform rank budget for choosing a generic role tuple. -/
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

theorem native (b:Base S) (p:S x):Dep S x:=(FiniteOver.self _).dep b b p

theorem descent (s:Base S) (t:Base T) (h:FiniteOver S T) (p:Dep T x):Dep S x:=
  (h.trans t (p.single t)).dep s (Gen.base _ _) (Gen.has _ (by simp))

theorem reduce (h:∀x∈l,Dep (Gen S r) x) (p:Dep (Gen S l) y):Dep (Gen S r) y:=by
  have b:=Gen.base S r
  have e:Below (Gen S l) (Gen (Gen S r) l):=Gen.down (Gen.sub _ _) (List.Subset.refl l)
  exact descent b (Gen.base _ _) (finite_gen b h) (p.lift e)

theorem double (S:K→Prop) (l r:List K):Gen (Gen S l) r=Gen S (l++r):=by
  refine funext fun v=>propext ⟨?_,?_⟩
  · exact fun e=>Gen.into (Gen.base S (l++r)) (Gen.down (.self _) (List.subset_append_left _ _))
      (fun w m=>Gen.has _ (List.mem_append_right _ m)) e
  exact fun e=>Gen.into (Gen.base (Gen S l) r) ((Gen.sub S l).trans (Gen.sub _ _)) (by
    intro w q
    rcases List.mem_append.mp q with m|m
    · exact Gen.sub _ _ (Gen.has _ m)
    exact Gen.has _ m) e

theorem shrink {b:List I} {f:I→K} (s:Base S) (no:¬Free S (b.map f)):
    ∃l:List I,l⊆b ∧ l.length<b.length ∧ ∀i∈b,Dep (Gen S (l.map f)) (f i):=by
  induction b generalizing S with
  | nil=>exact (no .nil).elim
  | cons x t ih=>
    by_cases e:Dep S (f x)
    · refine ⟨t,List.subset_cons_of_subset x (List.Subset.refl _),by simp,?_⟩
      intro i mi
      rcases List.mem_cons.mp mi with rfl|m
      · exact e.lift (Gen.sub _ _)
      exact native (Gen.base _ _) (Gen.has _ (List.mem_map_of_mem m))
    obtain ⟨l,u,v,z⟩:=ih (Gen.base S [f x]) (fun h=>no (.cons e h))
    refine ⟨x::l,List.cons_subset_cons _ u,by simpa using v,?_⟩
    intro i mi
    rcases List.mem_cons.mp mi with rfl|m
    · exact native (Gen.base _ _) (Gen.has _ (by simp))
    have p:=z _ m
    rw [double,List.singleton_append] at p
    exact p

abbrev Table (K:Type):=Role→List (Nat→K)

def bill (L:Table K):Nat:=(L .A).length+(L .B).length+(L .C).length+(L .D).length

def deal (A:Ultra) (τ σ:Nat→Nat) (b d:List (Nat→K)):Prop:=
  ∀x∈b,Dep (home A τ σ d) (pull A σ x)

def budget (A:Ultra) (τ σ:Nat→Nat) (X Y:Table K):Prop:=
  ∀i:Role,deal A τ σ (X i) (Y i)

theorem deal.trans {N:List (Nat→K)}
    (a:deal A τ σ L M) (b:deal A τ σ M N):deal A τ σ L N:=by
  intro x hx
  refine reduce (l:=M.map (pull A σ)) ?_ (a x hx)
  intro y m
  obtain ⟨z,h,rfl⟩:=List.mem_map.mp m
  exact b _ h

theorem deal.cert (h:deal A τ id L M):Cert A (fun B σ=>deal B τ σ L M):=by
  exact Cert.all L (R:=fun i B σ=>Dep (home B τ σ M) (pull B σ i))
    (fun i m=>relay (h _ m))

theorem budget.cert {X Y:Table K} (h:budget A τ id X Y):
    Cert A (fun B σ=>budget B τ σ X Y):=by
  obtain ⟨P,l,p⟩:= (h .A).cert
  obtain ⟨Q,m,q⟩:= (h .B).cert
  obtain ⟨R,n,r⟩:= (h .C).cert
  obtain ⟨S,o,s⟩:= (h .D).cert
  refine ⟨_,A.both (A.both l m) (A.both n o),?_⟩
  intro B σ w i
  cases i
  · exact p _ _ (B.more w (fun _ t=>t.1.1))
  · exact q _ _ (B.more w (fun _ t=>t.1.2))
  · exact r _ _ (B.more w (fun _ t=>t.2.1))
  exact s _ _ (B.more w (fun _ t=>t.2.2))

omit [Field K] in
theorem trim_bill {Y:Table K} {o:Role} (h:L.length<(Y o).length):
    bill (fun i=>if i=o then L else Y i)<bill Y:=by
  cases o <;> simp only [bill] <;> simp <;> omega

theorem least_cost {P:Nat→Prop} (a:P n):∃m,P m ∧ ∀k,P k→m≤k:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases e:∃k,k<n ∧ P k
    · obtain ⟨k,q,g⟩:=e
      exact ih _ q g
    exact ⟨_,a,fun k w=>Nat.le_of_not_lt (fun h=>e ⟨k,h,w⟩)⟩

end Census

end
end Aperture101.Motion

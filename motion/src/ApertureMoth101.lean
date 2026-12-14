import AperturePeat101
/- Specialization in the first two variables yields a genuine ordinary differential constraint. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

def Binds (m:Nat) (f:ChartCoef K) (x y:K) (l:List K):Prop:=
  script m f (x::y::l)=0 ∧ ∃a<m,∃b<m,script m (fun i=>f (a::b::i)) l≠0

def row_rank (S:K→Prop) (x y:K):Prop:=
  ∃a b:K,(a≠0∨b≠0) ∧ ∀P:Pen K,P.quiet S→a*P x+b*P y=0

theorem tight (ch:Unramified K) (s:Base S) (h:¬Free S [y,x]):row_rank S x y:=by
  by_cases i:Dep S y
  · exact ⟨0,1,.inr (by grind),fun P p=>by rw [p.dep ch s i];grind⟩
  have t:Dep (Gen S [y]) x:=Classical.byContradiction (fun n=>h (.cons i (.cons n .nil)))
  have a:∃P:Pen K,P.quiet S ∧ P y≠0:=by
    apply Classical.byContradiction
    intro e
    exact i (Know.dep ch s (fun P q=>Classical.byContradiction (fun n=>e ⟨P,q,n⟩)))
  obtain ⟨P,p,n⟩:=a
  refine ⟨P y,-P x,.inl n,?_⟩
  intro Q q
  let W:=Q.minus P (Q y*(P y)⁻¹)
  have r:W.quiet S:=by
    intro z m
    change Q z-Q y*(P y)⁻¹*P z=0
    rw [p m,q m];grind
  have v:W.quiet (Gen S [y]):=by
    apply r.gen
    intro z a
    have : z=y:=by simpa using a
    subst z
    change Q y-Q y*(P y)⁻¹*P y=0
    have g:=Field.mul_inv_cancel n
    grind
  have u:=v.dep ch (Gen.base _ _) t
  change Q x-Q y*(P y)⁻¹*P x=0 at u
  have g:=Field.mul_inv_cancel n
  grind

theorem Binds.no_pair {f:ChartCoef K} (ch:Unramified K) (s:Base S)
    (fs:∀j,S (f j)) (ll:∀i∈l,S i) (q:Binds m f x y l):¬Free S [y,x]:=by
  intro h
  cases h with
  | cons a j=>
    cases j with
    | cons b _=>
      obtain ⟨r,i,u,k,v,t⟩:=q
      have g:=ch.stripe_only (f:=fun j=>script m (fun d=>f (j::d)) (y::l))
        (fun j _=>script_valid (Gen.base _ _) (fun d _=>Gen.sub _ _ (fs _)) (by
          intro z c
          rcases List.mem_cons.mp c with rfl|w
          · exact Gen.has _ (by simp)
          · exact Gen.sub _ _ (ll z w))) (Gen.base _ _) b r i u
      exact t (ch.stripe_only (f:=fun d=>script m (fun o=>f (i::d::o)) l)
        (fun _ _=>script_valid s (fun _ _=>fs _) ll) s a g k v)


theorem Binds.valid {f:ChartCoef K} (q:Binds m f x y l):Valid m f (x::y::l):=by
  refine ⟨?_,q.1⟩
  obtain ⟨i,g,j,h,a⟩:=q.2
  apply Classical.byContradiction
  intro v
  apply a
  apply script_zero
  intro k u
  exact Classical.byContradiction (fun e=>v ⟨i::j::k,in_ilist.mpr
    ⟨i,g,_,in_ilist.mpr ⟨j,h,k,u,rfl⟩,rfl⟩,e⟩)

theorem carried {τ:Nat→Nat} {L:List (Nat→K)} {x y:Nat→K} {f:Nat→ChartCoef K}
    (v:A.p (fun n=>Binds m (f (τ n)) (x n) (y n) (L.map (fun g=>g n)))):
    Binds m (fun i=>Germ.mk A (fun n=>f (τ n) i))
      (Germ.mk A x) (Germ.mk A y) (L.map (Germ.mk A)):=by
  obtain ⟨a,e,u⟩:=A.some (List.range m)
    (fun n a=>∃b<m,script m (fun d=>f (τ n) (a::b::d)) (L.map (fun g=>g n))≠0)
    (A.more v (fun _ j=>by simpa only [List.mem_range] using j.2))
  obtain ⟨b,i,w⟩:=A.some (List.range m)
    (fun n b=>script m (fun d=>f (τ n) (a::b::d)) (L.map (fun g=>g n))≠0)
    (A.more u (fun _ j=>by simpa only [List.mem_range] using j))
  refine ⟨?_,a,List.mem_range.mp e,b,List.mem_range.mp i,?_⟩
  · exact (script_natural (A:=A) m (x::y::L) (fun n=>f (τ n))).trans
      ((agree_iff A _ (fun _=>0)).mpr (A.more v (fun _ t=>t.1)))
  intro q
  exact (diff_iff A _ (fun _=>0)).mpr w
    ((script_natural (A:=A) m L (fun n d=>f (τ n) (a::b::d))).symm.trans q)

def Chart (m:Nat):Test (ChartCoef K) V K:=fun x _ w D f e=>
  Binds m f (D (w e).1) (D (w e).2) (row5 0 x w e)

def Draw (m:Nat):Test (ChartCoef K) V K:=fun x _ w D f e=>
  Valid m f (D (w e).1::D (w e).2::row5 0 x w e)

end Pendulum

end
end Aperture101.Motion

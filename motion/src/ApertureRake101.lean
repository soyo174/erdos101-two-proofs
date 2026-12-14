import ApertureShoal101
/- Descend the tail coefficients independently, leaving the same two derivatives of the planar Motor. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Atrium
open Array101.Swift (Pen Map2 Know Arena directions)
open Array101.Pearl (xfield yfield)
variable {P Q L:Pen K} {a₀ b₀ u₀ v₀ x₀ y₀:K} {M:Motor K} {A:List (K×K×K)} {o:Bool}

omit [Field K] in
theorem Stamps.lifts (a:Below S T) (h:Stamps S M):Stamps T M:=by
  obtain ⟨p,q,b,c,d,e,i,j⟩:=h
  exact ⟨a p,a q,a b,a c,a d,a e,a i,a j⟩

omit [Field K] in
theorem Marked.lifts (a:Below S T) (h:Marked S A):Marked T A:=by
  intro p m
  exact ⟨a (h p m).1,a (h p m).2.1,a (h p m).2.2⟩

theorem Chart.pass (c:Chart S a b P Q) (f:Free (Arena S [a,b]) (z::l++[y,x]))
    (quiet:∀u∈z::l++[y,x],P u=0 ∧ Q u=0) {w e:K}
    (h:Gen (Arena S [a,b]) (l++[y,x]) w) (j:Gen (Arena S [a,b]) (l++[y,x]) e)
    (g:(P.minus Q x) (w+e*z)=0):
    (P.minus Q x) w=0 ∧ (P.minus Q x) e=0:=by
  let T:=Arena S [a,b]
  let G:=Gen T (l++[y,x])
  have t:=Arena.base S [a,b]
  have B:=Gen.base T (l++[y,x])
  have k:Below T G:=Gen.sub _ _
  have i:G x:=Gen.has _ (by simp)
  have ep:=Pen.into (P:=P) B k (fun _ d=>k (c.toMap2.first d))
    (fun _ h=>Gen.has T h)
    (fun y h=>by rw [(quiet y (.tail z h)).1];exact B.zero)
  have eq:=Pen.into (P:=Q) B k (fun _ d=>k (c.toMap2.second d))
    (fun _ h=>Gen.has T h)
    (fun y h=>by rw [(quiet y (.tail z h)).2];exact B.zero)
  have test {u:K} (r:G u):G ((P.minus Q x) u):=B.sub (ep r) (B.mul i (eq r))
  have zn:(P.minus Q x) z=0:=by
    obtain ⟨p,q⟩:=quiet z (.head _)
    change P z-x*Q z=0
    rw [p,q];grind
  rw [Pen.add,Pen.mul,zn] at g
  have b:=quad B (pop f t).2 (test h) (test j) B.zero (by grind only)
  exact ⟨b.1,b.2.1⟩

theorem Chart.peel (c:Chart S a b P Q) (f:Free (Arena S [a,b]) (l++[y,x]))
    (quiet:∀u∈l++[y,x],P u=0 ∧ Q u=0)
    (j:Stamps (Arena S [a,b]) M) (m:Marked (Arena S [a,b]) A) (eq:A.length=l.length)
    (g:(P.minus Q x) (M.X x y+draw A l false x)=0)
    (h:(P.minus Q x) (M.Y x y+draw A l true y)=0):
    Marked (Know S) A ∧ (P.minus Q x) (M.X x y)=0 ∧ (P.minus Q x) (M.Y x y)=0:=by
  induction A generalizing l with
  | nil=>
    have v:l=[]:=List.eq_nil_of_length_eq_zero eq.symm
    subst l
    simp only [draw,Semiring.add_zero] at g h
    exact ⟨(by intro _ r;cases r),g,h⟩
  | cons p A ih=>
    cases l with
    | nil=>simp at eq
    | cons z l=>
      let T:=Arena S [a,b]
      let G:=Gen T (l++[y,x])
      have t:=Arena.base S [a,b]
      have B:=Gen.base T (l++[y,x])
      have k:Below T G:=Gen.sub _ _
      have i:G x:=Gen.has _ (by simp)
      have o:G y:=Gen.has _ (by simp)
      have d:=stamps_into B (j.lifts k) i o
      have sub:Marked T A:=fun _ u=>m _ (.tail _ u)
      have L:∀r∈l,G r:=fun _ h=>Gen.has _ (List.mem_append_left _ h)
      have u:=m p (.head _)
      have j₀:G (plumb p false x):=B.add (k u.1) (B.mul (k u.2.2) i)
      have j₁:G (plumb p true y):=B.add (k u.2.1) (B.mul (k u.2.2) o)
      simp only [draw] at g h
      rw [show ∀a b c:K,a+(b+c)=(a+c)+b from by intros;grind] at g h
      obtain ⟨m₀,p₀⟩:=c.pass f quiet (B.add d.1 (marked_into B (sub.lifts k) L i false)) j₀ g
      obtain ⟨m₁,p₁⟩:=c.pass f quiet (B.add d.2 (marked_into B (sub.lifts k) L o true)) j₁ h
      have f':Free T (l++[y,x]):=(pop f t).1
      have x₀:=quiet x (by simp)
      have y₀:=quiet y (by simp)
      obtain ⟨v,w⟩:=ih f' (fun _ a=>quiet _ (.tail _ a)) sub (by simpa using eq) m₀ m₁
      have w₀:Free T [y,x]:=(split_rank (r:=l) t (rank_transport (r:=[y,x]++l) t f' (by simp) (fun _ a=>Gen.has _ (by simp at a ⊢;grind)))).1
      have r:=aux_const c rfl u w₀ x₀.1 x₀.2 y₀.1 y₀.2 p₀ p₁
      refine ⟨?_,w⟩
      intro b z
      rcases List.mem_cons.mp z with rfl|w
      · exact r
      exact v _ w
end Atrium
end
end Aperture101.Motion

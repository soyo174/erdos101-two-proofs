import ApertureTwig101
/- Freedom over an algebraic graft and reconstruction of a generic physical pair. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

theorem keeps_independent (s:Base S) (p:¬Dep S x) (u:∀i∈l,Dep S i):¬Dep (Gen S l) x:=by
  intro h
  have o:=Gen.base S l
  exact p (((finite_gen s u).trans o (h.single o)).dep s (Gen.base _ _) (Gen.has _ (by simp)))

theorem keeps_free (s:Base S) (p:Free S r) (u:∀i∈l,Dep S i):Free (Gen S l) r:=by
  induction p with
  | nil=>exact .nil
  | @cons S a r b d ih=>
    apply Free.cons (keeps_independent s b u)
    rw [gen_both,←adjoin]
    exact ih (Gen.base _ _) (fun i h=>(u _ h).lift (Gen.sub _ _))

theorem decoded (s:Base S) (i:x-y≠0)
    (p:S x) (q:S y) (r:S (a*x+b)) (u:S (a*y+b)):S a ∧ S b:=by
  have m:=s.mul (s.sub r u) (s.inv (s.sub p q) i)
  rw [show a*x+b-(a*y+b)=a*(x-y) by grind,Semiring.mul_assoc,Field.mul_inv_cancel i,
    Semiring.mul_one] at m
  have n:=s.sub r (s.mul m p)
  rw [show a*x+b-a*x=b by grind] at n
  exact ⟨m,n⟩

theorem points_free (s:Base S) (p:Free S [x,y,z,a,b]) (i:x-y≠0) :
    Free S [x,a*x+b] ∧ Free (Gen S [x,a*x+b]) [y,a*y+b]:=by
  let l:=[x,a*x+b,y,a*y+b,z]
  have t:=Gen.base S l
  have r:Gen S l x:=Gen.has _ (by simp [l])
  have q:Gen S l y:=Gen.has _ (by simp [l])
  obtain ⟨c,d⟩:=decoded (a:=a) (b:=b) t i r q
    (Gen.has _ (by simp [l])) (Gen.has _ (by simp [l]))
  have j:=rank_transport (r:=l) s p (by simp [l])
    (by simp [r,q,c,d,show Gen S l z from Gen.has _ (by simp [l])])
  have k:=split_rank (l:=[x,a*x+b,y,a*y+b]) (r:=[z]) s j
  exact split_rank (l:=[x,a*x+b]) (r:=[y,a*y+b]) s k.1

theorem free_step (s:Base S) (p:Free S [x,y,z,a,b]):¬Dep (Gen S [a,b,y,z]) x:=by
  have j:=rank_transport (r:=[a,b,y,z,x]) s p (by simp) (by
    intro k h
    apply Gen.has
    simp at *
    grind)
  have u:=split_rank (l:=[a,b,y,z]) (r:=[x]) s j
  cases u.2 with
  | cons q _=>exact q

def leaf (S:K→Prop) (a b c d x:K):=Dep (Gen S [x,a*x+b]) (c*x+d)

theorem force_slope (s:Base S) (p:Free S [x,y,z,a,b]) (i:y-z≠0)
    (h:leaf S a b c d y) (j:leaf S a b c d z)
    (grad:∀T:K→Prop,Base T→Below S T→T x→T (a*x+b)→T (c*x+d)→
       ∀f:K→K,Flux T f→(∀r,S r→f r=0)→f (c*x+d)=u*f x+v*f (a*x+b)) :
    c=u+v*a:=by
  let U:=Gen S [a,b,y,z]
  have t:=Gen.base S [a,b,y,z]
  have t₁:U a:=Gen.has _ (by simp)
  have t₂:U b:=Gen.has _ (by simp)
  have t₃:U y:=Gen.has _ (by simp)
  have t₄:U z:=Gen.has _ (by simp)
  let E:=Gen U [c*y+d,c*z+d]
  have e:=Gen.base U [c*y+d,c*z+d]
  have S₀:Below S U:=Gen.sub _ _
  have E₀:Below U E:=Gen.sub _ _
  obtain ⟨e₁,e₂⟩:=decoded (a:=c) (b:=d) e i (E₀ t₃) (E₀ t₄)
    (Gen.has _ (by simp)) (Gen.has _ (by simp))
  have r:¬Dep E x:=by
    apply keeps_independent t (free_step s p)
    intro v m
    simp at m
    rcases m with rfl|rfl
    · exact Dep.lift h (Gen.into t S₀ (by simp [t.add (t.mul t₁ t₃) t₂];exact t₃))
    exact Dep.lift j (Gen.into t S₀ (by simp [t.add (t.mul t₁ t₄) t₂];exact t₄))
  obtain ⟨D,f,w⟩:=extend_one e (Gen.base _ _).one (independent (idle e) e r _)
  have m:=Gen.base E [x]
  have up:Below E (Gen E [x]):=Gen.sub _ _
  have ex:Gen E [x] x:=Gen.has _ (by simp)
  have k:=(S₀.trans E₀)
  have v₀:=grad _ m (k.trans up) ex (m.add (m.mul (up (E₀ t₁)) ex) (up (E₀ t₂)))
    (m.add (m.mul (up e₁) ex) (up e₂)) D.fn D.flux (fun _ n=>f (k n))
  rw [D.add m (m.mul (up e₁) ex) (up e₂),D.add m (m.mul (up (E₀ t₁)) ex) (up (E₀ t₂)),
    D.mul (up e₁) ex,D.mul (up (E₀ t₁)) ex,f e₁,f e₂,f (E₀ t₁),f (E₀ t₂),w] at v₀
  simp only [idle] at v₀
  grind

theorem leaf_plane (o:Unramified K) (s:Base S) (p:Free S [x,y,z,a,b]) (i:x-y≠0) (j:y-z≠0)
    (g:leaf S a b c d x) (h:leaf S a b c d y) (k:leaf S a b c d z):
    ∃u v w:K,Dep S u ∧ Dep S v ∧ Dep S w ∧ c=u+v*a ∧ d=v*b+w:=by
  obtain ⟨p₀,p₁⟩:=points_free s p i
  obtain ⟨u,v,l,r,f⟩:=jacobian o s p₀ g
  have eq:=force_slope s p j h k f
  let U:=Gen S [x,a*x+b]
  let E:=Gen U [c*x+d]
  let w:=c*x+d-(u*x+v*(a*x+b))
  have e:=Gen.base U [c*x+d]
  have t:Below U E:=Gen.sub _ _
  have x₀:U x:=Gen.has _ (by simp)
  have x₁:U (a*x+b):=Gen.has _ (by simp)
  have q:E w:=e.sub (Gen.has _ (by simp)) (e.add (e.mul l (t x₀)) (e.mul r (t x₁)))
  have p₂:Free E [y,a*y+b]:=keeps_free (Gen.base _ _) p₁ (fun _ m=>by
    rw [List.mem_singleton.mp m];exact g)
  have d₀:d=v*b+w:=by unfold w;grind
  obtain ⟨u₀,v₀,w₀⟩:=descend_plane o s e ((Gen.sub _ _).trans t) p₂ l r q
    (by rw [show u*y+v*(a*y+b)+w=c*y+d by grind];exact h)
  exact ⟨u,v,w,u₀,v₀,w₀,eq,d₀⟩

end
end Aperture101.Motion

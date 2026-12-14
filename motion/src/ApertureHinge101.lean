import ApertureQuiver101
/- Extend a derivation of a predicate field to the ambient characteristic-zero field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {D:Diff S}
namespace Frontier

structure Tree (D:Diff S) where
  rel : K→K→Prop
  sub : ∀{a b x y}, rel a x→rel b y→rel (a-b) (x-y)
  mul : ∀{a b x y}, rel a x→rel b y→rel (a*b) (x*b+a*y)
  inv : ∀{a x},rel a x→a≠0→∃y,rel a⁻¹ y
  closed : ∀{a x},rel a x→∃y,rel x y
  unique : ∀{a x y},rel a x→rel a y→x=y
  contains : ∀{x},S x→rel x (D.fn x)

variable {p q r:Tree D}

def cover (p q:Tree D):Prop:=∀⦃x y⦄,p.rel x y→q.rel x y

theorem antisym (a:cover p q) (b:cover q p):p=q:=by
  have u:p.rel=q.rel:=funext fun _=>funext fun _=>propext ⟨fun i=>a i,fun i=>b i⟩
  cases p;cases q;cases u;rfl

def start (s:Below S T) (t:Base T) (E:Diff T) (j:Keeps D E):Tree D where
  rel x y:=T x ∧ E.fn x=y
  sub := by rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨t.sub a b,E.sub a b⟩
  mul := by rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨t.mul a b,E.mul a b⟩
  inv :=fun a n=>⟨_,t.inv a.1 n,rfl⟩
  closed :=by rintro _ _ ⟨a,rfl⟩;exact ⟨_,E.val a,rfl⟩
  unique :=fun a b=>a.2.symm.trans b.2
  contains :=fun a=>⟨s a,j a⟩

def peak (s:Base S) (w:Tree D→Prop) (h:Chain cover w):Tree D:=by
  by_cases e:∃p,w p
  · refine ⟨fun x y=>∃p,w p∧p.rel x y,?_,?_,?_,?_,?_,?_⟩
    · rintro _ _ _ _ ⟨p,o,a⟩ ⟨q,l,b⟩
      rcases h p o q l with k|k
      · exact ⟨q,l,q.sub (k a) b⟩
      exact ⟨p,o,p.sub a (k b)⟩
    · rintro _ _ _ _ ⟨p,o,a⟩ ⟨q,l,b⟩
      rcases h p o q l with k|k
      · exact ⟨q,l,q.mul (k a) b⟩
      exact ⟨p,o,p.mul a (k b)⟩
    · rintro _ _ ⟨p,o,a⟩ n
      obtain ⟨b,t⟩:=p.inv a n
      exact ⟨b,p,o,t⟩
    · rintro _ _ ⟨p,o,a⟩
      obtain ⟨b,t⟩:=p.closed a
      exact ⟨b,p,o,t⟩
    · rintro _ _ _ ⟨p,o,a⟩ ⟨q,l,b⟩
      rcases h p o q l with k|k
      · exact q.unique (k a) b
      exact p.unique a (k b)
    · exact fun a=>⟨e.choose,e.choose_spec,e.choose.contains a⟩
  exact start (.self S) s D (fun _ _=>rfl)

def join (s:Base S) (w:Tree D→Prop):Tree D:=
  if h:Chain cover w then peak s w h else start (.self S) s D (fun _ _=>rfl)

theorem upper (s:Base S) (w:Tree D→Prop) (h:Chain cover w) (p:Tree D) (l:w p):
    cover p (join s w):=by
  have e:∃q,w q:=⟨p,l⟩
  simp only [join,dif_pos h,peak,dif_pos e]
  exact fun _ _ u=>⟨p,l,u⟩

theorem lower (s:Base S) (w:Tree D→Prop) (h:Chain cover w) (p:Tree D)
    (l:∀q,w q→cover q p):cover (join s w) p:=by
  by_cases e:∃q,w q
  · simp only [join,dif_pos h,peak,dif_pos e]
    rintro _ _ ⟨q,o,u⟩;exact l q o u
  simp only [join,dif_pos h,peak,dif_neg e]
  rintro _ _ ⟨u,rfl⟩;exact p.contains u

def Dom (p:Tree D) (x:K):Prop:=∃y,p.rel x y

theorem field (s:Base S) (p:Tree D):Base (Dom p) where
  zero:=⟨_,p.contains s.zero⟩
  one:=⟨_,p.contains s.one⟩
  sub:=by rintro _ _ ⟨x,o⟩ ⟨y,l⟩;exact ⟨_,p.sub o l⟩
  mul:=by rintro _ _ ⟨x,o⟩ ⟨y,l⟩;exact ⟨_,p.mul o l⟩
  inv:=by rintro _ ⟨x,o⟩ n;exact p.inv o n

def run (p:Tree D) (x:K):K:=if h:Dom p x then Exists.choose h else 0

theorem used (m:Dom p x):p.rel x (run p x):=by
  rw [run,dif_pos m];exact Exists.choose_spec m

def der (p:Tree D) (s:Base S):Diff (Dom p) where
  fn:=run p
  val:=fun a=>p.closed (used a)
  sub:=fun a b=>p.unique (used ((field s p).sub a b)) (p.sub (used a) (used b))
  mul:=fun a b=>p.unique (used ((field s p).mul a b)) (p.mul (used a) (used b))

theorem improve (c:Unramified K) (s:Base S) (p:Tree D):
    ∃q:Tree D, cover p q ∧ (q=p→∀x,Dom p x):=by
  by_cases h:∀x,Dom p x
  · exact ⟨p,fun _ _ a=>a,fun _=>h⟩
  obtain ⟨x,n⟩:=Classical.not_forall.mp h
  obtain ⟨E,l⟩:=grow c (field s p) (der p s) [x]
  have u:Below S (Dom p):=fun _ a=>⟨_,p.contains a⟩
  have r:Keeps D E:=fun _ a=>(l (u a)).trans (p.unique (used (u a)) (p.contains a))
  let q:=start (u.trans (Gen.sub _ _)) (Gen.base _ _) E r
  refine ⟨q,fun x y v=>⟨Gen.sub _ _ ⟨y,v⟩,(l ⟨y,v⟩).trans (p.unique (used ⟨y,v⟩) v)⟩,?_⟩
  intro j
  have a:Dom q x:=⟨_,Gen.has _ (List.mem_singleton_self _),rfl⟩
  exact (n (j▸a)).elim

end Frontier

open Frontier in
theorem grow_all (c:Unramified K) (s:Base S) (D:Diff S):
    ∃E:Diff (fun _:K=>True),Keeps D E:=by
  obtain ⟨p,h⟩:=Trace.fixed (cover (D:=D)) (fun _ _ _ e=>e)
    (fun a b _ _ v=>b (a v)) (fun a b=>antisym a b)
    (join s) (fun p=>(improve c s p).choose) (upper s) (lower s)
    (fun p=>(improve c s p).choose_spec.1)
  have u:∀x,Dom p x:=(improve c s p).choose_spec.2 h
  let E:Diff (fun _:K=>True):=⟨run p,fun _=>trivial,
    fun {x y} _ _=>(der p s).sub (u x) (u y),
    fun {x y} _ _=>(der p s).mul (u x) (u y)⟩
  exact ⟨E,fun x a=>p.unique (used (u x)) (p.contains a)⟩

end
end Aperture101.Motion

import WrenTarget101
import SwiftFiber101
namespace Array101.Wren
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

variable {g:Role→Mark K} {i₁ i₂ i₃:Role} {σ τ ρ η:K}


structure Bed (F:K→Prop) (D:Pen K) (g:Role→Mark K) (s t:K):Prop where
  ch:Unramified K
  base:Base F
  tight:∀i,Dep F i→F i
  stable:D.stable F
  live:∀i,(g i).u=D (g i).x ∧ (g i).v=D (g i).y ∧
    (g i).l=D (g i).u ∧ (g i).m=D (g i).v
  pos:∀i,Free F [(g i).x,(g i).y]
  sep:∀i j:Role,i≠j→Separate F (g i) (g j)
  diff:∀i j:Role,i≠j→(g i).x≠(g j).x
  col:∀i,(g i).y=s*(g i).x+t
  up:∀i,High F (g i)

theorem Bed.jump (h:Bed F D g s t) (i:Role):
    (g i).v=s*(g i).u+D s*(g i).x+D t ∧
    (g i).m=s*(g i).l+2*D s*(g i).u+D (D s)*(g i).x+D (D t):=by
  obtain ⟨a,b,c,d⟩:=h.live i
  have u:(g i).v=s*(g i).u+D s*(g i).x+D t:=by
    rw [b,a,D.along (h.col i)];grind
  exact ⟨u,by rw [d,D.secondary u,←a,←c];grind⟩

theorem Bed.slope (h:Bed F D g s t) (i:Role):
    ∃P:Pen K,P.quiet (Own F (g i)) ∧ P s≠0:=by
  obtain ⟨j,d⟩:∃j:Role,j≠i:=by
    cases i
    · exact ⟨.B,by simp⟩
    all_goals exact ⟨.A,by simp⟩
  obtain ⟨_,Q,_,q,_,_,c,k⟩:=directions h.ch h.base (h.pos j)
  obtain ⟨P,_,a,b⟩:=(h.sep _ _ d).relay h.ch h.base q
  refine ⟨P,b,?_⟩
  obtain ⟨m,n,_⟩:=b.at_mark
  obtain ⟨u,v,_⟩:=a.at_mark
  have x:=P.along (h.col i)
  have y:=P.along (h.col j)
  grind

theorem Bed.independent (h:Bed F D g s t) (i:Role)
    (u:Clan F (g i) a) (v:Clan F (g i) b) (e:b=s*a):a=0 ∧ b=0:=by
  obtain ⟨P,q,j⟩:=h.slope i
  have f:=P.mul s a
  rw [← e,q.hull v,q.hull u] at f
  grind

theorem Bed.offset (h:Bed F D g s t) (n:i₂≠i₁) (k:High F (g i₂)):
    ∃P:Pen K,P.quiet (Own F (g i₁)) ∧ P s=0 ∧ P t=0 ∧ P (g i₂).x=0 ∧ P (D s)≠0:=by
  obtain ⟨Q,b,u,v,a,r⟩:=k.turn h.ch h.base
  obtain ⟨P,_,c,m⟩:=(h.sep _ _ n).relay h.ch h.base b
  obtain ⟨x₁,y₁,u₁,v₁,_⟩:=m.at_mark
  obtain ⟨x₂,y₂,u₂,v₂,_⟩:=c.at_mark
  have f:=P.freeze (h.col i₂) (h.col i₁) (h.diff _ _ n) (by grind) (by grind)
  refine ⟨P,m,f.1,f.2,x₂.trans u,?_⟩
  intro e
  have m₁:=P.secondary (h.jump i₁).1
  have m₂:=P.secondary (h.jump i₂).1
  have m₃:Q (g i₂).v=s*Q (g i₂).u:=by grind
  have zu:Clan F (g i₂) (Q (g i₂).u):=Know.sub _ (a (Gen.has F (by simp [data])))
  have zv:Clan F (g i₂) (Q (g i₂).v):=Know.sub _ (a (Gen.has F (by simp [data])))
  exact r.elim (fun z=>z (h.independent _ zu zv m₃).1) (fun z=>z (h.independent _ zu zv m₃).2)


theorem slope_in (f:Base F) (d:x≠u) (a:y=s*x+t) (b:v=s*u+t)
    (i:F x) (j:F y) (r:F u) (l:F v):F s ∧ F t:=by
  have n:x-u≠0:=by grind
  have e:s=(y-v)*(x-u)⁻¹:=by
    rw [show y-v=s*(x-u) by grind,Semiring.mul_assoc,Field.mul_inv_cancel n,Semiring.mul_one]
  have c:F s:=by rw [e];exact f.mul (f.sub j l) (f.inv (f.sub i r) n)
  exact ⟨c,by rw [show t=y-s*x by grind];exact f.sub j (f.mul c i)⟩

def Core (F:K→Prop) (D:Diff T) (g:Role→Mark K) (s t:K):Prop:=
  (∀i,T (g i).x ∧ T (g i).y ∧ (g i).u=D.fn (g i).x ∧ (g i).v=D.fn (g i).y ∧
     (g i).l=D.fn (g i).u ∧ (g i).m=D.fn (g i).v) ∧
  (∀i,Free F [(g i).x,(g i).y]) ∧
  (∀i j:Role,i≠j→Separate F (g i) (g j)) ∧
  (∀i,High F (g i)) ∧
  (∀i j:Role,i≠j→(g i).x≠(g j).x) ∧
  (∀i,(g i).y=s*(g i).x+t)

theorem seed {E:Diff T} (ch:Unramified K) (f:Base F) (t₀:∀i,Dep F i→F i)
    (b:Base T) (j:Below F T) (k:∀i,F i→F (E.fn i)) (h:Core F E g s t):
    ∃D:Pen K,Bed F D g s t ∧ D s=E.fn s ∧ D t=E.fn t:=by
  obtain ⟨c,p,q,u,r,o⟩:=h
  obtain ⟨X,m⟩:=wind ch b E
  obtain ⟨l,d⟩:=slope_in b (r .A .B (by simp)) (o .A) (o .B)
    (c .A).1 (c .A).2.1 (c .B).1 (c .B).2.1
  refine ⟨X,⟨ch,f,t₀,?_,?_,p,q,r,o,u⟩,m l,m d⟩
  · intro i i₀;rw [m (j i₀)];exact k i i₀
  intro i
  obtain ⟨a,b',l,n,e,w⟩:=c i
  have eu:T (g i).u:=by rw [l];exact E.val a
  have ev:T (g i).v:=by rw [n];exact E.val b'
  exact ⟨l.trans (m a).symm,n.trans (m b').symm,e.trans (m eu).symm,w.trans (m ev).symm⟩

theorem extend (ch:Unramified K) (b:Base F) (f:Free F l) (a:P.quiet (Gen F l))
    (j:P x≠0):Free F (l++[x]):=by
  induction l generalizing F with
  | nil=>
    exact .cons (fun h=>j ((a.nest (Gen.sub _ _)).dep ch b h)) .nil
  | cons y l ih=>
    cases f with
    | cons u v=>
      rw [List.cons_append]
      exact .cons u (ih (Gen.base _ _) v (by rw [adjoin];exact a))

theorem addPair (ch:Unramified K) (b:Base F) (f:Free F l)
    (a:P.quiet (Gen F l)) (c:Q.quiet (Gen F l))
    (n:P u≠0) (m:Q u≠0) (e:P v+x*P u=0) (w:Q v+y*Q u=0) (j:x≠y):
    Free F (l++[u,v]):=by
  have h:=extend ch b f a n
  let R:=(P.times (Q u)).minus Q (P u)
  have o:R.quiet (Gen F (l++[u])):=by
    have d:Below (Gen F (l++[u])) (Gen (Gen F l) [u]):=by
      apply Gen.into (Gen.base _ _) ((Gen.sub _ _).trans (Gen.sub _ _))
      intro i m
      rcases List.mem_append.mp m with r|r
      · exact Gen.sub _ _ (Gen.has _ r)
      exact Gen.has _ r
    apply Pen.quiet.nest _ d
    apply ((a.times (Q u)).sub c (P u)).gen
    simp only [List.mem_singleton]
    intro i hi;subst i;simp only [Pen.minus,Pen.times];grind
  have r:R v≠0:=by simp only [R,Pen.minus,Pen.times];grind
  simpa using extend ch b h o r


theorem Bed.four (h:Bed F D g s t) (d:i₁≠i₂):
    Free F [s,t,(g i₁).x,(g i₂).x]:=by
  obtain ⟨P,Q,a,b,e,_,j,n⟩:=directions h.ch h.base (h.pos i₂)
  obtain ⟨P',p,c,v⟩:=(h.sep _ _ d.symm).relay h.ch h.base a
  obtain ⟨Q',q,l,w⟩:=(h.sep _ _ d.symm).relay h.ch h.base b
  obtain ⟨x,y,_⟩:=v.at_mark
  obtain ⟨x',y',_⟩:=w.at_mark
  have r:=c.at_mark.1.trans e
  have u:=l.at_mark.1.trans j
  have z:=l.at_mark.2.1.trans n
  have m:=extend h.ch h.base (h.pos i₁) (p.gen (by simp [x,y]))
    (x:=(g i₂).x) (by grind)
  have v₀:=extend h.ch h.base m (q.gen (by simp [x',y',u]))
    (x:=(g i₂).y) (by grind)
  apply rank_transport h.base v₀ (by simp)
  have k:=Gen.base F [s,t,(g i₁).x,(g i₂).x]
  have z₀:∀i:Role,i=i₁∨i=i₂→Gen F [s,t,(g i₁).x,(g i₂).x] (g i).y:=by
    intro i ie;rw [h.col];exact k.add (k.mul (Gen.has _ (by simp)) (Gen.has _ (by simp;grind)))
      (Gen.has _ (by simp))
  intro i ie
  simp at ie
  rcases ie with rfl|rfl|rfl|rfl
  · exact Gen.has _ (by simp)
  · exact z₀ _ (.inl rfl)
  · exact Gen.has _ (by simp)
  exact z₀ _ (.inr rfl)

theorem Bed.six (h:Bed F D g s t) (d:i₁≠i₂):
    Free F [s,t,D s,D t,(g i₁).x,(g i₂).x]:=by
  obtain ⟨P,m,a,b,c,v⟩:=h.offset d.symm (h.up _)
  obtain ⟨Q,n,x,y,z,w⟩:=h.offset d (h.up _)
  obtain ⟨x₁,_,u₁,v₁,_⟩:=m.at_mark
  obtain ⟨x₂,_,u₂,v₂,_⟩:=n.at_mark
  have e:=P.secondary (h.jump i₁).1
  have f:=Q.secondary (h.jump i₂).1
  have j:=addPair h.ch h.base (h.four d) ((m.nest (Gen.sub _ _)).gen (by simp [a,b,c,x₁]))
    ((n.nest (Gen.sub _ _)).gen (by simp [x,y,z,x₂])) v w
    (v:=D t) (by grind) (by grind) (h.diff _ _ d)
  apply rank_transport h.base j (by simp)
  intro i ie;apply Gen.has;simp at ie ⊢;grind

theorem six (ch:Unramified K):Six K:=by
  intro F f b T h D j k g c p q u v s t l
  obtain ⟨X,a,m,n⟩:=seed ch f b h j k (g:=g) (s:=s) (t:=t) ⟨c,p,q,u,v,l⟩
  rw [←m,←n]
  exact a.six (by simp)

end
end Array101.Wren

#print axioms Array101.Wren.six
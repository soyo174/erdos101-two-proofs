import WrenRise101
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


def Block (F:K→Prop) (D:Pen K) (g:Role→Mark K) (s t:K) (i j k:Role):Prop:=
  Free F [s,t,D s,D t,(g i).x,(g j).x,(g k).x]

theorem Block.spin (a:Block F D g s t i₁ i₂ i₃) (b:Base F):
    Block F D g s t i₂ i₃ i₁:=by
  unfold Block at *
  apply rank_transport b a (by simp)
  intro i e;apply Gen.has;simp at e ⊢;grind

theorem Block.flip (a:Block F D g s t i₁ i₂ i₃) (b:Base F):
    Block F D g s t i₂ i₁ i₃:=by
  unfold Block at *
  apply rank_transport b a (by simp)
  intro i e;apply Gen.has;simp at e ⊢;grind

structure Blow (F:K→Prop) (D:Pen K) (g:Role→Mark K) (s t:K) (i j k:Role)
    (a b:K) (P:Pen K):Prop where
  quiet:P.quiet F
  line:P s=0 ∧ P t=0
  left:P (g i).x=a
  right:P (g j).x=0
  last:P (g k).x=0
  flux:P (D s)*(g i).x+P (D t)=b ∧ P (D s)*(g j).x+P (D t)=0

theorem Bed.blow (h:Bed F D g s t) (d:i₁≠i₂) (n:Narrow F (g i₃))
    (k:Swing F D g s t i₁ i₂ a b P) (m:¬Block F D g s t i₁ i₂ i₃):
    Blow F D g s t i₁ i₂ i₃ a b (P.bracket D):=by
  obtain ⟨q,⟨u,v⟩,⟨x,y⟩,⟨w,l⟩,⟨z,r⟩,f⟩:=k
  have j:P (g i₃).x=0:=Classical.byContradiction fun o=>
    m (extend h.ch h.base (h.six d) (q.gen (by simp [u,v,x,y,w,z])) o)
  have cy:=P.along (h.col i₃)
  have cv:=P.secondary (h.jump i₃).1
  have c:=h.narrow i₃ n q j (by grind) (by grind)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i e
    change P (D i)-D (P i)=0
    rw [q (h.stable e),q e,D.zero];grind
  · simp only [Pen.bracket,u,v,x,y,D.zero];grind
  · simp only [Pen.bracket,←(h.live i₁).1,w,l,D.zero];grind
  · simp only [Pen.bracket,←(h.live i₂).1,z,r,D.zero];grind
  · simp only [Pen.bracket,←(h.live i₃).1,j,c.1,D.zero];grind
  simp only [Pen.bracket,x,y,D.zero];grind

theorem Bed.mixed (h:Bed F D g s t) (d:i₁≠i₂) (e:i₂≠i₃)
    (n:Narrow F (g i₃)) (w:Rise F (g i₁)) (m:¬Narrow F (g i₁)):
    Block F D g s t i₁ i₂ i₃:=by
  obtain ⟨P,k⟩:=h.kick d w m
  apply Classical.byContradiction
  intro no
  obtain ⟨q,⟨u,v⟩,x,y,z,f⟩:=h.blow d n k no
  have a:=h.diff _ _ d
  have g₁:(P.bracket D) (D s)=0:=by grind
  have g₂:(P.bracket D) (D t)=0:=by grind
  have l:Block F D g s t i₂ i₃ i₁:=extend h.ch h.base (h.six e)
    (q.gen (by simp [u,v,g₁,g₂,y,z])) (x:=(g i₁).x) (by grind)
  exact no ((l.spin h.base).spin h.base)

theorem Bed.all_narrow (h:Bed F D g s t) (d:i₁≠i₂) (d':i₁≠i₃) (e:i₂≠i₃)
    (n:Narrow F (g i₃)) (n':Narrow F (g i₂)) (w:Rise F (g i₁))
    (l:Free F [s,t,(g i₁).x,(g i₂).x,(g i₃).x]):
    Block F D g s t i₁ i₂ i₃:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨P,b,b₀,k⟩:=h.boost d w
  obtain ⟨Q,b',b₁,k'⟩:=h.boost d' w
  obtain ⟨q,⟨u,v⟩,x,y,z,f⟩:=h.blow d n k no
  have no':¬Block F D g s t i₁ i₃ i₂:=fun p=>no ((p.spin h.base).flip h.base |>.spin h.base |>.spin h.base)
  obtain ⟨q',⟨u',v'⟩,x',z',y',f'⟩:=h.blow d' n' k' no'
  have g₁:(P.bracket D) (D s)≠0:=by grind
  have g₂:(Q.bracket D) (D s)≠0:=by grind
  have j:=addPair h.ch h.base l (q.gen (by simp [u,v,x,y,z])) (q'.gen (by simp [u',v',x',y',z']))
    g₁ g₂ (v:=D t) (by grind) (by grind) (h.diff _ _ e)
  apply no
  unfold Block
  apply rank_transport h.base j (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

theorem Bed.seven (h:Bed F D g s t)
    (w:∀i,Rise F (g i)) (a:Narrow F (g .A))
    (f:Free F [s,t,(g .A).x,(g .B).x,(g .C).x]):
    Block F D g s t .A .B .C:=by
  by_cases b:Narrow F (g .B)
  · by_cases c:Narrow F (g .C)
    · exact h.all_narrow (by simp) (by simp) (by simp) c b (w .A) f
    have e:=h.mixed (i₂:=.B) (by simp) (by simp) a (w .C) c
    exact (((e.flip h.base).spin h.base).spin h.base)
  have e:=h.mixed (i₂:=.C) (by simp) (by simp) a (w .B) b
  exact ((e.spin h.base).spin h.base)

theorem seven (ch:Unramified K):Seven K:=by
  intro F f b T h D j k g c p q u v s t l w a y
  obtain ⟨X,r,m,n⟩:=seed ch f b h j k (g:=g) (s:=s) (t:=t) ⟨c,p,q,u,v,l⟩
  rw [←m,←n]
  exact r.seven w a y

end
end Array101.Wren

#print axioms Array101.Wren.seven
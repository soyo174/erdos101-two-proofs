import SwiftAxis101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

variable {g:Role→Mark K} {i₁ i₂ i₃:Role} {σ τ ρ η:K}

theorem Pen.quiet.at_mark (a:P.quiet (Own F p)):P p.x=0 ∧ P p.y=0 ∧ P p.u=0 ∧
    P p.v=0 ∧ P p.l=0 ∧ P p.m=0:=by
  repeat' first | constructor | exact a (Gen.has F (by simp [data]))

theorem Pen.matching.at_mark (a:P.matching Q (Own F p)):P p.x=Q p.x ∧ P p.y=Q p.y ∧
    P p.u=Q p.u ∧ P p.v=Q p.v ∧ P p.l=Q p.l ∧ P p.m=Q p.m:=by
  repeat' first | constructor | exact a (Gen.has F (by simp [data]))

theorem Pen.along (P:Pen K) (e:y=s*x+t):P y=P s*x+s*P x+P t:=by
  rw [e,P.add,P.mul]

theorem Pen.secondary (P:Pen K) (e:v=s*u+σ*x+τ):
    P v=P s*u+s*P u+(P σ*x+σ*P x)+P τ:=by
  rw [e,P.add,P.add,P.mul,P.mul]

structure Sky (F:K→Prop) (D:Pen K) (g:Role→Mark K) (s t:K):Prop where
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
  low:¬High F (g .A)
  up:High F (g .B)
  up':High F (g .C)

theorem Sky.jump (h:Sky F D g s t) (i:Role):
    (g i).v=s*(g i).u+D s*(g i).x+D t ∧
    (g i).m=s*(g i).l+2*D s*(g i).u+D (D s)*(g i).x+D (D t):=by
  obtain ⟨a,b,c,d⟩:=h.live i
  have u:(g i).v=s*(g i).u+D s*(g i).x+D t:=by
    rw [b,a,D.along (h.col i)];grind
  exact ⟨u,by rw [d,D.secondary u,←a,←c];grind⟩

theorem Sky.slope (h:Sky F D g s t) (i:Role):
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

theorem move_in (ch:Unramified K) (_b:Base F) (a:l⊆data p) (z:x∈data p)
    (no:¬Dep (Gen F l) x):
    ∃P:Pen K,P.quiet (Gen F l) ∧ P.stable (Own F p) ∧ P x=1:=by
  obtain ⟨Q,c,r⟩:=move_one ch (Gen.base _ _) no z
  obtain ⟨P,f⟩:=wind ch (Gen.base _ _) Q
  have b₀:Below (Own F p) (Gen (Gen F l) (data p)):=Gen.down (Gen.sub _ _) (List.Subset.refl _)
  have b₁:Below (Gen (Gen F l) (data p)) (Own F p):=Gen.into (Gen.base _ _)
    (Gen.down (.self _) a) (fun _ m=>Gen.has _ m)
  refine ⟨P,fun i h=>(f (Gen.sub _ _ h)).trans (c _ h),?_,(f (Gen.has _ z)).trans r⟩
  intro i h
  rw [f (b₀ h)]
  exact b₁ (Q.val (b₀ h))

theorem High.turn (a:High F p) (ch:Unramified K) (b:Base F):
    ∃P:Pen K,P.quiet F ∧ P p.x=0 ∧ P p.y=0 ∧ P.stable (Own F p) ∧ (P p.u≠0∨P p.v≠0):=by
  have z:∃i:K,(i=p.u∨i=p.v) ∧ ¬Dep (Gen F [p.x,p.y]) i:=by
    apply Classical.byContradiction
    intro no
    exact a ⟨Classical.byContradiction fun d=>no ⟨_,.inl rfl,d⟩,
      Classical.byContradiction fun d=>no ⟨_,.inr rfl,d⟩⟩
  obtain ⟨i,k,no⟩:=z
  obtain ⟨P,u,v,e⟩:=move_in (p:=p) ch b (by simp [data]) (by simp [data];grind) no
  exact ⟨P,u.nest (Gen.sub _ _),u (Gen.has _ (by simp)),u (Gen.has _ (by simp)),v,by grind⟩
end
end Array101.Swift
#print axioms Array101.Swift.High.turn
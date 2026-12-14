import WrenBed101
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


theorem Bed.narrow (h:Bed F D g s t) (i:Role) (a:Narrow F (g i)) (m:P.quiet F)
    (x:P (g i).x=0) (y:P (g i).y=0) (e:P (g i).v=s*P (g i).u):
    P (g i).u=0 ∧ P (g i).v=0:=by
  by_cases u:Dep (Gen F [(g i).x,(g i).y]) (g i).u
  · have b:=(m.gen (by simp [x,y])).dep h.ch (Gen.base _ _) u
    exact ⟨b,by grind⟩
  have v:=Or.resolve_right a u
  obtain ⟨Q,b,c,j⟩:=move_in (p:=g i) h.ch h.base (by simp [data]) (by simp [data]) u
  have qx:=b (Gen.has _ (show (g i).x∈[(g i).x,(g i).y] by simp))
  have qy:=b (Gen.has _ (show (g i).y∈[(g i).x,(g i).y] by simp))
  have z:P (g i).v-P (g i).u*Q (g i).v=0:=by
    have r:=(m.sub (b.nest (Gen.sub _ _)) (P (g i).u))
    refine Pen.quiet.dep (r.gen ?_) h.ch (Gen.base _ _) v
    intro k u;simp at u
    simp only [Pen.minus];grind
  have n:Q (g i).v≠s:=by
    intro bad
    have g₀:=h.independent i (a:=Q (g i).u) (b:=Q (g i).v)
      (Know.sub _ (c (Gen.has _ (by simp [data])))) (Know.sub _ (c (Gen.has _ (by simp [data]))))
      (by grind)
    grind
  grind

theorem Bed.thrust (h:Bed F D g s t) (i:Role) (a:Rise F (g i)):
    ∃P:Pen K,P.quiet F ∧ P (g i).x=0 ∧ P (g i).y=0 ∧ P (g i).u=0 ∧
       P (g i).v=0 ∧ P (g i).m-s*P (g i).l≠0:=by
  obtain ⟨z,u,n⟩:∃z:K,(z=(g i).l∨z=(g i).m) ∧
      ¬Dep (Gen F [(g i).x,(g i).y,(g i).u,(g i).v]) z:=by
    apply Classical.byContradiction
    intro no
    exact a ⟨Classical.byContradiction fun d=>no ⟨_,.inl rfl,d⟩,
      Classical.byContradiction fun d=>no ⟨_,.inr rfl,d⟩⟩
  obtain ⟨P,b,c,j⟩:=move_in (p:=g i) h.ch h.base (by simp [data]) (by simp [data];grind) n
  refine ⟨P,b.nest (Gen.sub _ _),b (Gen.has _ (by simp)),b (Gen.has _ (by simp)),
    b (Gen.has _ (by simp)),b (Gen.has _ (by simp)),?_⟩
  intro bad
  have g₀:=h.independent i (a:=P (g i).l) (b:=P (g i).m)
    (Know.sub _ (c (Gen.has _ (by simp [data])))) (Know.sub _ (c (Gen.has _ (by simp [data]))))
    (by grind)
  grind

theorem Bed.wide (h:Bed F D g s t) (i:Role) (a:Rise F (g i)) (n:¬Narrow F (g i)):
    ∃P:Pen K,P.quiet F ∧ P (g i).x=0 ∧ P (g i).y=0 ∧ P (g i).u=1 ∧ P (g i).v=s ∧
      P (g i).m=s*P (g i).l+2*D s:=by
  obtain ⟨X,f,r⟩:=soar h.ch (Gen.base _ _) (fun d=>n (.inr d))
  obtain ⟨Y,b,j⟩:=soar h.ch (Gen.base _ _) (fun d=>n (.inl d))
  have xx:=f (Gen.has _ (show (g i).x∈[(g i).x,(g i).y] by simp))
  have xy:=f (Gen.has _ (show (g i).y∈[(g i).x,(g i).y] by simp))
  have yx:=b (Gen.has _ (show (g i).x∈[(g i).x,(g i).y,(g i).u] by simp))
  have yy:=b (Gen.has _ (show (g i).y∈[(g i).x,(g i).y,(g i).u] by simp))
  have yu:=b (Gen.has _ (show (g i).u∈[(g i).x,(g i).y,(g i).u] by simp))
  let R:=X.plus Y (s-X (g i).v)
  have m:R.quiet F:=(f.nest (Gen.sub _ _)).add (b.nest (Gen.sub _ _)) _
  obtain ⟨H,q,ax,ay,au,av,d⟩:=h.thrust i a
  let c:=(2*D s+s*R (g i).l-R (g i).m)*(H (g i).m-s*H (g i).l)⁻¹
  refine ⟨R.plus H c,m.add q _,?_,?_,?_,?_,?_⟩
  · simp only [R,Pen.plus];grind
  · simp only [R,Pen.plus];grind
  · simp only [R,Pen.plus];grind
  · simp only [R,Pen.plus];grind
  have dc:c*(H (g i).m-s*H (g i).l)=2*D s+s*R (g i).l-R (g i).m:=by
    unfold c
    rw [Semiring.mul_assoc,Field.inv_mul_cancel d,Semiring.mul_one]
  change R (g i).m+c*H (g i).m=s*(R (g i).l+c*H (g i).l)+2*D s
  grind


structure Swing (F:K→Prop) (D:Pen K) (g:Role→Mark K) (s t:K) (i j:Role) (a b:K)
    (P:Pen K):Prop where
  quiet:P.quiet F
  line:P s=0 ∧ P t=0
  speed:P (D s)=0 ∧ P (D t)=0
  left:P (g i).x=0 ∧ P (g i).u=a
  right:P (g j).x=0 ∧ P (g j).u=0
  flux:P (D (D s))*(g i).x+P (D (D t))=b ∧ P (D (D s))*(g j).x+P (D (D t))=0

theorem Bed.swing (h:Bed F D g s t) (d:i₁≠i₂)
    (q:P.quiet F) (ax:P (g i₁).x=0) (ay:P (g i₁).y=0)
    (au:P (g i₁).u=a) (av:P (g i₁).v=s*a)
    (m:P (g i₁).m=s*P (g i₁).l+2*D s*a+b):
    ∃R:Pen K,Swing F D g s t i₁ i₂ a b R:=by
  obtain ⟨R,f,k,n⟩:=(h.sep _ _ d).relay h.ch h.base q
  obtain ⟨x₁,y₁,u₁,v₁,l₁,m₁⟩:=k.at_mark
  obtain ⟨x₂,y₂,u₂,v₂,l₂,m₂⟩:=n.at_mark
  have x:=h.diff _ _ d
  have j:=R.freeze (h.col _) (h.col _) x (by grind) (by grind)
  have o:=R.secondary (h.jump i₁).1
  have l:=R.secondary (h.jump i₂).1
  have i:R (D s)=0 ∧ R (D t)=0:=by grind
  have w:=R.tertiary j.1 i.1 (h.jump i₁).2
  have p:=R.tertiary j.1 i.1 (h.jump i₂).2
  exact ⟨R,f,j,i,⟨x₁.trans ax,u₁.trans au⟩,⟨x₂,u₂⟩,by grind⟩

theorem Bed.boost (h:Bed F D g s t) (d:i₁≠i₂) (w:Rise F (g i₁)):
    ∃P:Pen K,∃b:K,b≠0 ∧ Swing F D g s t i₁ i₂ 0 b P:=by
  obtain ⟨Q,q,x,y,u,v,n⟩:=h.thrust i₁ w
  obtain ⟨P,m⟩:=h.swing (b:=Q (g i₁).m-s*Q (g i₁).l) d q x y u (by grind) (by grind)
  exact ⟨P,_,n,m⟩

theorem Bed.kick (h:Bed F D g s t) (d:i₁≠i₂) (w:Rise F (g i₁)) (n:¬Narrow F (g i₁)):
    ∃P:Pen K,Swing F D g s t i₁ i₂ 1 0 P:=by
  obtain ⟨Q,q,x,y,u,v,m⟩:=h.wide _ w n
  exact h.swing d q x y u (by grind) (by grind)

end
end Array101.Wren

#print axioms Array101.Wren.Bed.kick
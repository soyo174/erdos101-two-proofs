import SwiftFlight101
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


abbrev Land (F:K→Prop) (p:Mark K):K→Prop:=Arena F [p.x,p.y]

structure Map2 (F:K→Prop) (x y:K) (P Q:Pen K):Prop where
  fst:P.quiet F
  snd:Q.quiet F
  xx:P x=1
  xy:P y=0
  yx:Q x=0
  yy:Q y=1

theorem Map2.first (m:Map2 F x y P Q):P.stable (Arena F [x,y]):=by
  have b:=Arena.base F [x,y]
  apply Pen.carry
  · intro j h;rw [m.fst h];exact b.zero
  simp [m.xx,m.xy,b.zero,b.one]

theorem Map2.second (m:Map2 F x y P Q):Q.stable (Arena F [x,y]):=by
  have b:=Arena.base F [x,y]
  apply Pen.carry
  · intro j h;rw [m.snd h];exact b.zero
  simp [m.yx,m.yy,b.zero,b.one]

theorem Map2.expand (m:Map2 F x y P Q) (a:H.quiet F) (f:Arena F [x,y] z):
    H z=H x*P z+H y*Q z:=by
  have u:=f.test ((a.sub m.fst (H x)).sub m.snd (H y)) (by
    intro i h
    change H i-H x*P i-H y*Q i=0
    simp at h
    grind [m.xx,m.xy,m.yx,m.yy])
  change H z-H x*P z-H y*Q z=0 at u
  grind

theorem Map2.comm (m:Map2 F x y P Q) (f:Arena F [x,y] z):
    P (Q z)=Q (P z):=by
  have u:=f.test (m.fst.com m.snd) (by
    intro i h
    change P (Q i)-Q (P i)=0
    simp at h
    rcases h with rfl|rfl
    · rw [m.yx,m.xx,P.zero,Q.one];grind
    · rw [m.yy,m.xy,P.one,Q.zero];grind)
  change P (Q z)-Q (P z)=0 at u
  grind

theorem Sky.map2 (h:Sky F D g s t) (i:Role):
    ∃P Q:Pen K,Map2 F (g i).x (g i).y P Q:=by
  obtain ⟨P,Q,a,b,c,d,e,f⟩:=directions h.ch h.base (h.pos i)
  exact ⟨P,Q,⟨a,b,c,d,e,f⟩⟩

theorem Sky.floor (h:Sky F D g s t):Below (Own F (g .A)) (Land F (g .A)):=by
  have z:Dep (Gen F [(g .A).x,(g .A).y]) (g .A).u ∧ Dep (Gen F [(g .A).x,(g .A).y]) (g .A).v:=
    Classical.byContradiction fun e=>h.low e
  have u:=Know.of_dep h.ch (Gen.base _ _) z.1
  have v:=Know.of_dep h.ch (Gen.base _ _) z.2
  obtain ⟨x,y,i,j⟩:=h.live .A
  have sub:=Arena.sub F [(g .A).x,(g .A).y]
  have a:D.stable (Land F (g .A)):=Pen.carry (fun _ k=>sub (h.stable k)) (by
    intro p r;simp at r;rcases r with rfl|rfl
    · rw [← x];exact u
    rw [← y];exact v)
  apply Gen.into (Arena.base _ _) sub
  intro p r
  simp [data] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Arena.has _ (by simp)
  · exact Arena.has _ (by simp)
  · exact u
  · exact v
  · rw [i];exact a u
  rw [j];exact a v

theorem Pen.quiet.land (a:P.quiet (Own F p)):P.quiet (Land F p):=
  (a.nest (Gen.down (.self F) (by simp [data]))).hull

theorem Sky.freezeA (h:Sky F D g s t) (r:P.quiet F)
    (a:P (g .A).y=s*P (g .A).x)
    (c:P (g .A).v=s*P (g .A).u+D s*P (g .A).x):P.quiet (Own F (g .A)):=by
  have u:=h.floor (Gen.has _ (show (g .A).u∈data (g .A) by simp [data]))
  have v:=h.floor (Gen.has _ (show (g .A).v∈data (g .A) by simp [data]))
  obtain ⟨X,Y,m⟩:=h.map2 .A
  have n:P (g .A).x=0:=by
    apply Classical.byContradiction
    intro b
    have e:=m.expand r u
    have f:=m.expand r v
    have k:D s=X (g .A).v+s*Y (g .A).v-s*(X (g .A).u+s*Y (g .A).u):=by grind
    obtain ⟨Q,q,g₀,t₀⟩:=h.offset (i₁:=.A) (i₂:=.B) (by simp) h.up
    apply t₀
    rw [congrArg Q.fn k,Q.sub,Q.add,Q.mul,Q.mul,Q.add,Q.mul,g₀,
      q.land (m.first v),q.land (m.second v),q.land (m.first u),q.land (m.second u)]
    grind
  apply Pen.quiet.nest (S:=Land F (g .A)) _ h.floor
  exact (r.gen (by simp [n,a];grind)).hull


theorem Sky.other (h:Sky F D g s t) (i:Role):∃j:Role,j≠i ∧ j≠.A ∧ High F (g j):=by
  by_cases z:i=.B
  · exact ⟨.C,by simp [z],by simp,h.up'⟩
  exact ⟨.B,Ne.symm z,by simp,h.up⟩

theorem Sky.test (h:Sky F D g s t) (i:Role) (r:P.quiet F)
    (a:P (g i).y=s*P (g i).x)
    (c:P (g i).v=s*P (g i).u+D s*P (g i).x):
    P (g i).m=s*P (g i).l+2*D s*P (g i).u+D (D s)*P (g i).x:=by
  obtain ⟨j,d,e,_⟩:=h.other i
  obtain ⟨Q,q,m,n⟩:=(h.sep _ _ d.symm).relay h.ch h.base r
  obtain ⟨x₁,y₁,u₁,v₁,l₁,m₁⟩:=m.at_mark
  obtain ⟨x₂,y₂,u₂,v₂,l₂,m₂⟩:=n.at_mark
  obtain ⟨ps,pt⟩:=Q.freeze (h.col i) (h.col j) (h.diff _ _ d.symm) (by grind) (by grind)
  have v:=Q.secondary (h.jump j).1
  have u:=Q.secondary (h.jump i).1
  have st:Q (D s)=0 ∧ Q (D t)=0:=by
    have f:=h.diff _ _ d
    grind
  have f:=Q.secondary (h.jump .A).1
  have w:=Q.along (h.col .A)
  obtain ⟨x₃,y₃,u₃,v₃,l₃,m₃⟩:=(h.freezeA q (by grind) (by grind)).at_mark
  have k:=Q.tertiary ps st.1 (h.jump j).2
  have k':=Q.tertiary ps st.1 (h.jump .A).2
  have z:Q (D (D s))=0 ∧ Q (D (D t))=0:=by
    have d':=h.diff _ _ e
    grind
  have l:=Q.tertiary ps st.1 (h.jump i).2
  grind

end
end Array101.Swift

#print axioms Array101.Swift.Sky.test
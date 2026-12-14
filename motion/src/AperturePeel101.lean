import ApertureRake101
/- Descent through a free graph axis on the strength of just one generic target; applies simultaneously to all other targets. -/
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

theorem planar (h:Free T (l++[y,x])) (b:Base T):Free T [y,x]:=
  (split_rank (r:=l) b (rank_transport (r:=[y,x]++l) b h (by simp)
    (fun _ a=>Gen.has _ (by simp at a ⊢;grind)))).1

theorem Chart.clean (c:Chart S a b P Q) (f:Free (Arena S [a,b]) (l++[y,x]))
    (quiet:∀u∈l++[y,x],P u=0 ∧ Q u=0)
    (j:Stamps (Arena S [a,b]) M) (m:Marked (Arena S [a,b]) A) (eq:A.length=l.length)
    (h:painted M A x y l u v)
    (r:Arena S ((a*x+b)::l++[y,x]) u) (s:Arena S ((a*x+b)::l++[y,x]) v):
    Marked (Know S) A ∧ Gloss P Q M:=by
  have p:=quiet x (by simp)
  have q:=quiet y (by simp)
  have d:∀z∈(a*x+b)::l++[y,x],(P.minus Q x) z=0:=by
    intro z h
    change P z-x*Q z=0
    change z∈(a*x+b)::(l++[y,x]) at h
    rcases List.mem_cons.mp h with rfl|t
    · rw [P.add,Q.add,P.mul,Q.mul,c.xx,c.yx,c.xy,c.yy,p.1,p.2];grind
    rw [(quiet _ t).1,(quiet _ t).2];grind
  have k:=c.fst.sub c.snd x
  have r₀:=r.test k d
  have s₀:=s.test k d
  rw [h.1] at r₀
  rw [h.2] at s₀
  obtain ⟨A,r₁,s₁⟩:=c.peel f quiet j m eq r₀ s₀
  refine ⟨A,compare (Arena.base S [a,b]) j c.toMap2.first c.toMap2.second
     (planar f (Arena.base _ _)) ?_ ?_⟩
  · change P (M.X x y)-x*Q (M.X x y)=0 at r₁
    simp only [Motor.X,xfield,P.add,Q.add,P.mul,Q.mul,p.1,p.2,q.1,q.2] at r₁
    simp only [jets,Motor.X,xfield]
    grind only
  · change P (M.Y x y)-x*Q (M.Y x y)=0 at s₁
    simp only [Motor.Y,yfield,P.add,Q.add,P.mul,Q.mul,p.1,p.2,q.1,q.2] at s₁
    simp only [jets,Motor.Y,yfield]
    grind only

theorem through (ch:Unramified K) (w:Base S) (f:Free S ([a,b]++(l++[y,x])))
    (j:Stamps (Arena S [a,b]) M) (m:Marked (Arena S [a,b]) A) (eq:A.length=l.length)
    (h:painted M A x y l u v)
    (r:Arena S ((a*x+b)::l++[y,x]) u) (s:Arena S ((a*x+b)::l++[y,x]) v):
    ∃N:Motor K,∃B:List (Rail K),Stamps (Know S) N ∧ Marked (Know S) B ∧
    B.length=A.length+1 ∧ ∀x y u v:K,∀l:List K,
      painted M A x y l u v→painted N B x y ((a*x+b)::l) u v:=by
  let z:=l++[y,x]
  let T:=Gen S z
  have g:=Gen.base S z
  have F:=rank_transport (r:=z++[a,b]) w f (by simp [z])
    (fun _ t=>Gen.has _ (by simp [z] at t ⊢;grind))
  obtain ⟨P,Q,p,q,i₀,i₁,i₂,i₃⟩:=directions ch g (split_rank w F).2
  have c:Chart S a b P Q:=⟨⟨p.nest (Gen.sub _ _),q.nest (Gen.sub _ _),i₀,i₁,i₂,i₃⟩,ch,w⟩
  have e:=upgrade ch (Gen.base S [a,b]) (split_rank w f).2 (Arena.base S [a,b])
    (fun _ i=>i)
  obtain ⟨u₀,v₀⟩:=c.clean e
    (fun _ i=>⟨p (Gen.has S i),q (Gen.has S i)⟩) j m eq h r s
  obtain ⟨N,g,α,β,γ,a₀,b₀,c₀,k⟩:=c.descend j v₀
  refine ⟨N,(α,β,γ)::A,g,?_,rfl,?_⟩
  · intro z t
    rcases List.mem_cons.mp t with rfl|v
    · exact ⟨a₀,b₀,c₀⟩
    exact u₀ _ v
  intro x y u v l h
  obtain ⟨m,n⟩:=k x y
  obtain ⟨r,s⟩:=h
  simp only [painted,draw,plumb,rail,↓reduceIte]
  grind only

end Atrium
end
end Aperture101.Motion

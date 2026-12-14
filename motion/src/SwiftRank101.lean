import SwiftWing101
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


theorem notTwo (ch:Unramified K):(2:K)≠0:=by
  have a:=ch 2 (by decide)
  rw [show ((2:Nat):K)=2 by rw [Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero];grind] at a
  exact a

theorem notThree (ch:Unramified K):(3:K)≠0:=by
  have a:=ch 3 (by decide)
  rw [show ((3:Nat):K)=3 by rw [Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero];grind] at a
  exact a

theorem Sky.velocities (h:Sky F D g s t) (i:Role)
    (k:¬Dep (Gen F [(g i).x,(g i).y]) (g i).u):
    Dep (Gen F [(g i).x,(g i).y,(g i).u]) (g i).v:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨P,a,pa,p⟩:=move_in (p:=g i) h.ch h.base (by simp [data]) (by simp [data]) k
  obtain ⟨Q,b,qb,q⟩:=move_in (p:=g i) h.ch h.base (by simp [data]) (by simp [data]) no
  have px:=a (Gen.has _ (show (g i).x∈[(g i).x,(g i).y] by simp))
  have py:=a (Gen.has _ (show (g i).y∈[(g i).x,(g i).y] by simp))
  have qx:=b (Gen.has _ (show (g i).x∈[(g i).x,(g i).y,(g i).u] by simp))
  have qy:=b (Gen.has _ (show (g i).y∈[(g i).x,(g i).y,(g i).u] by simp))
  have qu:=b (Gen.has _ (show (g i).u∈[(g i).x,(g i).y,(g i).u] by simp))
  have test:=h.test i ((a.nest (Gen.sub _ _)).add (b.nest (Gen.sub _ _)) (s-P (g i).v))
    (by simp only [Pen.plus];grind) (by simp only [Pen.plus];grind)
  simp only [Pen.plus] at test
  have e:2*D s=(P (g i).m+(s-P (g i).v)*Q (g i).m)-
        s*(P (g i).l+(s-P (g i).v)*Q (g i).l):=by grind
  obtain ⟨j,d,_,k⟩:=h.other i
  obtain ⟨R,c,z,m⟩:=h.offset d k
  have d' := congrArg R.fn e
  have hl:Own F (g i) (g i).l:=Gen.has _ (by simp [data])
  have hm:Own F (g i) (g i).m:=Gen.has _ (by simp [data])
  have hv:Own F (g i) (g i).v:=Gen.has _ (by simp [data])
  rw [R.mul,R.two,R.sub,R.add,R.mul,R.sub,R.mul,R.add,R.mul,R.sub,
      z,c (pa hv),c (pa hm),c (pa hl),c (qb hm),c (qb hl)] at d'
  have nz:=notTwo h.ch
  grind

structure Pivot (F:K→Prop) (p:Mark K) (z:K):Prop where
  free:¬Dep (Gen F [p.x,p.y]) z
  side:(z=p.u)∨(z=p.v ∧ Land F p p.u)
  control:Below (Own F p) (Arena F [p.x,p.y,z])

theorem Pivot.mem (k:Pivot F p z):z∈data p:=by
  rcases k.side with a|⟨a,_⟩ <;> simp [data,a]

theorem Sky.fixedAcc (h:Sky F D g s t) (i:Role)
    (b:[(g i).x,(g i).y,z]⊆data (g i))
    (c:Arena F [(g i).x,(g i).y,z] (g i).u) (d:Arena F [(g i).x,(g i).y,z] (g i).v)
    (e:w=(g i).l∨w=(g i).m):
    Arena F [(g i).x,(g i).y,z] w:=by
  apply Know.of_dep h.ch (Gen.base _ _)
  apply Classical.byContradiction
  intro no
  obtain ⟨P,r,a,j⟩:=move_in (p:=g i) h.ch h.base b (by simp [data];grind) no
  have px:=r (Gen.has _ (show (g i).x∈[(g i).x,(g i).y,z] by simp))
  have py:=r (Gen.has _ (show (g i).y∈[(g i).x,(g i).y,z] by simp))
  have pu:=r.hull c
  have pv:=r.hull d
  have f:=h.test i (r.nest (Gen.sub _ _)) (by grind) (by grind)
  have q:=h.independent i (a:=P (g i).l) (b:=P (g i).m)
    (Know.sub _ (a (Gen.has _ (by simp [data])))) (Know.sub _ (a (Gen.has _ (by simp [data]))))
    (by grind)
  grind

theorem Sky.pivot (h:Sky F D g s t) (i:Role) (a:High F (g i)):
    ∃z:K,Pivot F (g i) z:=by
  obtain ⟨z,n,m,u,v⟩:∃z:K,¬Dep (Gen F [(g i).x,(g i).y]) z ∧
      (z=(g i).u∨(z=(g i).v ∧ Land F (g i) (g i).u)) ∧
      Arena F [(g i).x,(g i).y,z] (g i).u ∧ Arena F [(g i).x,(g i).y,z] (g i).v:=by
    by_cases k:Dep (Gen F [(g i).x,(g i).y]) (g i).u
    · have b:=Know.of_dep h.ch (Gen.base _ _) k
      exact ⟨_,fun j=>a ⟨k,j⟩,.inr ⟨rfl,b⟩,b.lift (Gen.down (.self _) (by simp)),Arena.has _ (by simp)⟩
    exact ⟨_,k,.inl rfl,Arena.has _ (by simp),Know.of_dep h.ch (Gen.base _ _) (h.velocities i k)⟩
  have j:[(g i).x,(g i).y,z]⊆data (g i):=by
    rcases m with x|⟨x,_⟩ <;> simp [data,x]
  refine ⟨z,n,m,Gen.into (Arena.base _ _) (Arena.sub _ _) ?_⟩
  intro t k
  simp [data] at k
  rcases k with rfl|rfl|rfl|rfl|k
  · exact Arena.has _ (by simp)
  · exact Arena.has _ (by simp)
  · exact u
  · exact v
  exact h.fixedAcc i j u v k

end
end Array101.Swift

#print axioms Array101.Swift.Sky.pivot
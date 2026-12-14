import ApertureGarnet101
/- Propagation of an algebraic projective velocity from one point to both free witnesses on its line. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {P Q:Diff T} {f:K→K} {i₁ j₁ p₁ p₂ q₁ q₂ x₁ y₁ z₁:K}

open Array101.Pearl (xfield yfield)
variable {A B C D E F:K} {x₂ y₂ z₂:K}

def Equip (S:K→Prop) (p q r t m n i j:K):=∀e∈[p,q,r,t,m,n,i,j],Dep S e

def conform (p q r t m n i j x y u v:K):=
  u=xfield p r t i j x y ∧ v=yfield q m n i j x y

theorem GaugeData.equip (h:GaugeData P Q x y u v p₁ p₂ i₁ j₁ q₁ q₂ i j)
    (c:Duo S T x y P Q):Equip S p₁ p₂ i₁ j₁ q₁ q₂ i j:=by
  unfold Equip
  simp
  exact ⟨h.pu.algebraic c,h.pv.algebraic c,h.ca.algebraic c,h.cb.algebraic c,
    h.cc.algebraic c,h.cd.algebraic c,h.ci.algebraic c,h.cj.algebraic c⟩

theorem along_curve (f:¬Dep (Gen S [x,y]) a)
    (h:Equip S p₁ p₂ i₁ j₁ q₁ q₂ i j)
    (l:Dep (Gen S [x,y]) u) (r:Dep (Gen S [x,y]) v)
    (e:v-a*u=yfield p₂ q₁ q₂ i j x y-a*xfield p₁ i₁ j₁ i j x y):
    conform p₁ p₂ i₁ j₁ q₁ q₂ i j x y u v:=by
  let T:=Gen S [x,y]
  let L:=[u,v,p₁,p₂,i₁,j₁,q₁,q₂,i,j]
  have b:=Gen.base T L
  have j₀:Below T (Gen T L):=Gen.sub _ _
  have g:¬Dep (Gen T L) a:=by
    apply keeps_independent (Gen.base _ _) f
    unfold L
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨l,r,fun _ m=>(h _ m).lift (Gen.sub _ _)⟩
  have l₁:=j₀ (show T x from Gen.has _ (by simp))
  have l₂:=j₀ (show T y from Gen.has _ (by simp))
  have m:=b.add (b.mul (Gen.has T (b:=L) (x:=i) (by simp [L])) l₁)
    (b.mul (Gen.has _ (x:=j) (by simp [L])) l₂)
  have q:Gen T L (xfield p₁ i₁ j₁ i j x y):=by
    exact b.add (b.add (b.add (Gen.has _ (by simp [L])) (b.mul (Gen.has _ (by simp [L])) l₁))
      (b.mul (Gen.has _ (by simp [L])) l₂)) (b.mul m l₁)
  have w:Gen T L (yfield p₂ q₁ q₂ i j x y):=by
    exact b.add (b.add (b.add (Gen.has _ (by simp [L])) (b.mul (Gen.has _ (by simp [L])) l₁))
      (b.mul (Gen.has _ (by simp [L])) l₂)) (b.mul m l₂)
  have u₀:Gen T L u:=Gen.has _ (by simp [L])
  have v₀:Gen T L v:=Gen.has _ (by simp [L])
  have t:=cubic_drop b g (b.sub v₀ w) (b.sub u₀ q) b.zero b.zero (by grind)
  unfold conform
  grind

def traveling (S:K→Prop) (a b x u v:K):=
  Free S [x,a*x+b]→Dep (Gen S [x,a*x+b]) u ∧ Dep (Gen S [x,a*x+b]) v

theorem projected_triple (ch:Unramified K) (s:Base S) (p:Free S [b,a,x,y,z])
    (h₁:traveling S a b x x₁ x₂) (h₂:traveling S a b y y₁ y₂) (h₃:traveling S a b z z₁ z₂)
    (l:x₂-a*x₁=c*x+d) (m:y₂-a*y₁=c*y+d) (n:z₂-a*z₁=c*z+d):
    ∃p q r t u v i j:K, Equip S p q r t u v i j ∧
      conform p q r t u v i j x (a*x+b) x₁ x₂ ∧
      conform p q r t u v i j y (a*y+b) y₁ y₂ ∧
      conform p q r t u v i j z (a*z+b) z₁ z₂:=by
  have j:y-z≠0:=by
    intro e
    have v:y=z:=by grind
    have r:=rank_shortens s p (r:=[b,a,x,z]) (fun u m=>Gen.has _ (by simp [v] at m ⊢;grind))
    simp at r
  have v:=rank_transport (r:=[x,y,z,a,b]) s p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind))
  have v₁:=independent_angle s v
  have v₂:=independent_angle s (rank_transport (r:=[y,z,x,a,b]) s p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind)))
  have v₃:=independent_angle s (rank_transport (r:=[z,x,y,a,b]) s p (by simp)
    (fun u m=>Gen.has _ (by simp at m ⊢;grind)))
  obtain ⟨u₁,u₂⟩:=h₁ v₁.1
  obtain ⟨r₁,r₂⟩:=h₂ v₂.1
  obtain ⟨t₁,t₂⟩:=h₃ v₃.1
  obtain ⟨P,Q,g⟩:=exists_duo ch s v₁.1 u₁ u₂
  obtain ⟨f,o⟩:=pinned_curve g s v j u₁ u₂ r₁ r₂ t₁ t₂ l m n
  obtain ⟨a₀,b₀,u,v,w,t,i,k,q⟩:=g.integrate
    (Gen.has _ (by simp)) (Gen.has _ (by simp)) f
  exact ⟨a₀,b₀,u,v,w,t,i,k,q.equip g,⟨q.L,q.M⟩,
    along_curve v₂.2 (q.equip g) r₁ r₂ (m.trans (q.normal y l o).symm),
    along_curve v₃.2 (q.equip g) t₁ t₂ (n.trans (q.normal z l o).symm)⟩

end
end Aperture101.Motion

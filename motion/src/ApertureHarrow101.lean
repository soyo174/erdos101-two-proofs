import ApertureRain101
/- One generic anchoring sightline controls the corresponding normal component algebraically. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Glint Meridian
open Sundial (Unary)
variable {F:ChartCoef K} {P:Nat→Nat→K} {g:K→K} {h:Nat→K→K}
  {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ z₁ z₂ w₁ w₂ c₁ c₂ d₁ d₂:K}

def Active (S:K→Prop) (n:Nat) (F:ChartCoef K):Prop:=
  (∀i∈ilist n 4,S (F i)) ∧ ∃i∈ilist n 4,F i≠0

def crosscut (n:Nat) (F:ChartCoef K) (a b:K) (i j:Nat):K:=
  script n (fun l=>F (i::j::l)) [a,b]

theorem Active.visible (ch:Unramified K) (s:Base S) (f:Active S n F) (p:Free S [b,a]):
    (∀i<n,∀j<n,Gen S [b,a] (crosscut n F a b i j)) ∧
    ∃i<n,∃j<n,crosscut n F a b i j≠0:=by
  constructor
  · intro i u j v
    exact script_valid (l:=[a,b]) (Gen.base S [b,a])
      (fun k q=>Gen.sub _ _ (f.1 _ (i_cons u (i_cons v q))))
      (fun _ h=>Gen.has _ (by simp at h ⊢;grind))
  obtain ⟨w,h,j⟩:=f.2
  obtain ⟨i,u,v,r,rfl⟩:=in_ilist.mp h
  obtain ⟨l,m,z,y,rfl⟩:=in_ilist.mp r
  refine ⟨i,u,l,m,fun g=>j ?_⟩
  exact script_untied (l:=[a,b]) ch s (by simpa using p) n (fun d=>F (i::l::d))
    (fun k h=>f.1 _ (i_cons u (i_cons m h))) g _ y

theorem Base.solve (s:Base S) (a₁:S x₁) (a₂:S x₂) (e:x₁≠x₂)
    (b₁:S y₁) (b₂:S y₂) (l:y₁=x₁*z+w) (r:y₂=x₂*z+w):S z ∧ S w:=by
  have q:=s.sub a₁ a₂
  have nz:x₁-x₂≠0:=by grind
  have h:=s.mul (s.sub b₁ b₂) (s.inv q nz)
  rw [show y₁-y₂=z*(x₁-x₂) by grind,Semiring.mul_assoc,Field.mul_inv_cancel nz,
    Semiring.mul_one] at h
  exact ⟨h,by rw [show w=y₁-x₁*z by grind];exact s.sub b₁ (s.mul a₁ h)⟩

structure Target (K:Type) where
  x : K
  y : K
  u : K
  v : K

def Known (T:K→Prop) (q:Target K):Prop:=T q.x ∧ T q.y ∧ T q.u ∧ T q.v

structure Shot (n:Nat) (F:ChartCoef K) (p q:Target K) (s:K):Prop where
  sight : ∃t σ τ:K,p.y=s*p.x+t ∧ q.y=s*q.x+t ∧
    p.v-s*p.u=σ*p.x+τ ∧ q.v-s*q.u=σ*q.x+τ ∧ script n F [σ,τ,s,t]=0

variable {P Q H:Target K}

theorem Shot.normal (ch:Unramified K) (s:Base S) (t:Base T) (l:Below S T)
    (f:Active S n F) (p:Free T [P.x,P.y]) (q:Free S [Q.x,Q.y]) (m:Known T Q)
    (r:Shot n F P Q a):
    Gen T [P.x,P.y] a ∧ ¬T a ∧ Dep (Gen T [P.x,P.y]) (P.v-a*P.u):=by
  obtain ⟨b,z,w,h,j,g,u,o⟩:=r.sight
  have d:P.x≠Q.x:=by
    intro g
    cases p with
    | cons v _=>exact v ((FiniteOver.self T).dep t t (g ▸ m.1))
  have c:=Gen.base T [P.x,P.y]
  have i:=Gen.sub T [P.x,P.y]
  obtain ⟨as₁,bs₁⟩:=Base.solve (x₁:=P.x) (x₂:=Q.x) (y₁:=P.y) (y₂:=Q.y) (z:=a) (w:=b) c
    (Gen.has _ (by simp)) (i m.1) d (Gen.has _ (by simp)) (i m.2.1)
    (by rw [h];grind) (by rw [j];grind)
  have na:¬T a:=by
    intro ha
    have b₀:T b:=by
      rw [show b=Q.y-a*Q.x by grind]
      exact t.sub m.2.1 (t.mul ha m.1)
    have z':=rank_shortens (r:=[P.x]) t p (by
      have ha₀:=Gen.sub T [P.x]
      have b₁:=Gen.base T [P.x]
      have x₀:Gen T [P.x] P.x:=Gen.has _ (by simp)
      simp
      exact ⟨x₀,by rw [h];exact b₁.add (b₁.mul (ha₀ ha) x₀) (ha₀ b₀)⟩)
    simp at z'
  refine ⟨as₁,na,?_⟩
  have four:=freeOver q t l (by simp [m.1,m.2.1]) p
  have fr:Free S [b,a,Q.x,P.x]:=by
    apply rank_transport s four (by simp)
    let M:=[b,a,Q.x,P.x]
    have v:=Gen.base S M
    have e₀:Gen S M b:=Gen.has _ (by simp [M])
    have e₁:Gen S M a:=Gen.has _ (by simp [M])
    have e₂:Gen S M Q.x:=Gen.has _ (by simp [M])
    have e₃:Gen S M P.x:=Gen.has _ (by simp [M])
    simp
    exact ⟨e₂,by rw [j];exact v.add (v.mul e₁ e₂) e₀,e₃,
      by rw [h];exact v.add (v.mul e₁ e₃) e₀⟩
  obtain ⟨pair,e⟩:=split_rank (l:=[b,a]) (r:=[Q.x,P.x]) s fr
  obtain ⟨truth,yes⟩:=f.visible ch s pair
  have below:Below (Gen S [b,a]) (Gen T [P.x,P.y]):=
    Gen.into c (fun _ q=>i (l q)) (by simp [bs₁,as₁])
  have nx:¬Dep (Gen S [b,a]) Q.x:=by cases e with | cons v _=>exact v
  have z₁:=wall_pin (z:=z) ch (Gen.base _ _) c below truth yes nx (i m.1)
    (c.sub (i m.2.2.2) (c.mul as₁ (i m.2.2.1))) (by
      rw [show Q.v-a*Q.u-Q.x*z=w by grind]
      exact o)
  have Z:=algebraic c
  have emb:Below (Gen T [P.x,P.y]) (Dep (Gen T [P.x,P.y])):=
    fun _ h=>(FiniteOver.self _).dep c c h
  rw [g,show w=Q.v-a*Q.u-z*Q.x by grind]
  exact Z.add (Z.mul z₁ (emb (Gen.has _ (by simp))))
    (Z.sub (emb (c.sub (i m.2.2.2) (c.mul as₁ (i m.2.2.1)))) (Z.mul z₁ (emb (i m.1))))

end Ridge
end
end Aperture101.Motion

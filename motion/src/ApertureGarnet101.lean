import ApertureVista101
/- A generic angular parameter may be varied with all line data fixed, forcing the projective system. -/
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

theorem independent_angle (s:Base S) (h:Free S [x,y,z,a,b]):
    Free S [x,a*x+b] ∧ ¬Dep (Gen S [x,a*x+b]) a:=by
  let l:=[x,a*x+b,a,y,z]
  have t:=Gen.base S l
  have u:Gen S l x:=Gen.has _ (by simp [l])
  have v:Gen S l a:=Gen.has _ (by simp [l])
  have q:Gen S l (a*x+b):=Gen.has _ (by simp [l])
  have p:Gen S l b:=by
    have k:=t.sub q (t.mul v u)
    rw [show a*x+b-a*x=b by grind] at k
    exact k
  have d:Free S l:=rank_transport s h (by simp [l]) (by
     intro m n
     simp at n
     have r:Gen S l y:=Gen.has _ (by simp [l])
     have w:Gen S l z:=Gen.has _ (by simp [l])
     grind)
  obtain ⟨f,m⟩:=split_rank (l:=[x,a*x+b]) (r:=[a,y,z]) s d
  cases m with
  | cons j _=>exact ⟨f,j⟩

theorem pivot_const {P Q:Diff (JointField S x (a*x+b) u v)} (s:Duo S (JointField S x (a*x+b) u v) x (a*x+b) P Q)
    (p:Base T) (kv:Below S T) (t₁:T a) (t₂:T b) (t₃:T c) (t₄:T d)
    (j:¬Dep (JointField S x (a*x+b) u v) a)
    (m:¬Dep T x) (vel:v-a*u=c*x+d):
    Straight P Q u v ∧ c=P.fn v+a*Q.fn v-a*(P.fn u+a*Q.fn u):=by
  obtain ⟨D,k,w⟩:=extend_one p (Gen.base _ _).one (independent (idle p) p m _)
  obtain ⟨E,h⟩:=grow s.ch (Gen.base _ _) D [u,v]
  let M:=Gen (Gen T [x]) [u,v]
  have r:=Gen.base (Gen T [x]) [u,v]
  have k₀:Below T (Gen T [x]):=Gen.sub _ _
  have k₁:Below (Gen T [x]) M:=Gen.sub _ _
  have k₂:Below T M:=k₀.trans k₁
  have y₀:Gen T [x] x:=Gen.has _ (by simp)
  have l:M x:=k₁ y₀
  have sub:Below (JointField S x (a*x+b) u v) M:=
    Gen.into r (Gen.into r (kv.trans k₂)
       (by simp [l];exact r.add (r.mul (k₂ t₁) l) (k₂ t₂)))
       (by simp [show M u from Gen.has _ (by simp),show M v from Gen.has _ (by simp)])
  have b₀ (i:K) (v:T i): E.fn i=0:=(h (k₀ v)).trans (k v)
  have n:E.fn x=1:=(h y₀).trans w
  have v₁:E.fn (a*x+b)=a:=by
    rw [E.add r (r.mul (k₂ t₁) l) (k₂ t₂),E.mul (k₂ t₁) l,b₀ _ t₁,b₀ _ t₂,n];grind
  have p₀:JointField S x (a*x+b) u v u:=Gen.has _ (by simp)
  have q₀:JointField S x (a*x+b) u v v:=Gen.has _ (by simp)
  have eq:E.fn v-a*E.fn u=c:=by
    have e:=congrArg E.fn vel
    rw [E.sub (sub q₀) (r.mul (k₂ t₁) (sub p₀)),E.mul (k₂ t₁) (sub p₀),
        E.add r (r.mul (k₂ t₃) l) (k₂ t₄),E.mul (k₂ t₃) l,b₀ _ t₁,b₀ _ t₃,b₀ _ t₄,n] at e
    grind
  have quiet(i:K)(w:S i):E.fn i=0:=b₀ _ (kv w)
  have e₀:=s.straight sub E.flux quiet n v₁ (b₀ _ t₁) (k₂ t₁) r j p₀ q₀
    (by rw [eq,b₀ _ t₃])
  have e₁:=(s.along sub E.flux quiet n v₁ (b₀ _ t₁) (k₂ t₁) r p₀).1
  have e₂:=(s.along sub E.flux quiet n v₁ (b₀ _ t₁) (k₂ t₁) r q₀).1
  exact ⟨e₀,by rw [←e₁,←e₂,eq]⟩

theorem pinned_curve {P Q:Diff (JointField S x (a*x+b) x₁ x₂)}
    (g:Duo S (JointField S x (a*x+b) x₁ x₂) x (a*x+b) P Q)
    (s:Base S) (p:Free S [x,y,z,a,b]) (i:y-z≠0)
    (l₁:Dep (Gen S [x,a*x+b]) x₁) (l₂:Dep (Gen S [x,a*x+b]) x₂)
    (m₁:Dep (Gen S [y,a*y+b]) y₁) (m₂:Dep (Gen S [y,a*y+b]) y₂)
    (n₁:Dep (Gen S [z,a*z+b]) z₁) (n₂:Dep (Gen S [z,a*z+b]) z₂)
    (l:x₂-a*x₁=c*x+d) (m:y₂-a*y₁=c*y+d) (n:z₂-a*z₁=c*z+d):
    Straight P Q x₁ x₂ ∧ c=P.fn x₂+a*Q.fn x₂-a*(P.fn x₁+a*Q.fn x₁):=by
  let U:=Gen S [a,b,y,z]
  have t:=Gen.base S [a,b,y,z]
  have t₁:U a:=Gen.has _ (by simp)
  have t₂:U b:=Gen.has _ (by simp)
  have t₃:U y:=Gen.has _ (by simp)
  have t₄:U z:=Gen.has _ (by simp)
  let E:=Gen U [y₁,y₂,z₁,z₂]
  have e:=Gen.base U [y₁,y₂,z₁,z₂]
  have S₀:Below S U:=Gen.sub _ _
  have E₀:Below U E:=Gen.sub _ _
  have h₁:E y₁:=Gen.has _ (by simp)
  have h₂:E y₂:=Gen.has _ (by simp)
  have h₃:E z₁:=Gen.has _ (by simp)
  have h₄:E z₂:=Gen.has _ (by simp)
  obtain ⟨e₁,e₂⟩:=decoded (a:=c) (b:=d) e i (E₀ t₃) (E₀ t₄)
    (by rw [←m];exact e.sub h₂ (e.mul (E₀ t₁) h₁))
    (by rw [←n];exact e.sub h₄ (e.mul (E₀ t₁) h₃))
  have r:¬Dep E x:=by
    apply keeps_independent t (free_step s p)
    have r₁:Below (Gen S [y,a*y+b]) U:=Gen.into t S₀
      (by simp;exact ⟨t₃,t.add (t.mul t₁ t₃) t₂⟩)
    have r₂:Below (Gen S [z,a*z+b]) U:=Gen.into t S₀
      (by simp;exact ⟨t₄,t.add (t.mul t₁ t₄) t₂⟩)
    intro k h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · exact m₁.lift r₁
    · exact m₂.lift r₁
    · exact n₁.lift r₂
    · exact n₂.lift r₂
  have o:¬ Dep (JointField S x (a*x+b) x₁ x₂) a:=by
    apply keeps_independent (Gen.base _ _) (independent_angle s p).2
    intro k h
    simp at h
    rcases h with rfl|rfl
    · exact l₁
    exact l₂
  exact pivot_const g e (S₀.trans E₀) (E₀ t₁) (E₀ t₂) e₁ e₂ o r l

end
end Aperture101.Motion

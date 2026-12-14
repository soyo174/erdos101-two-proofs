import ApertureFractionJet101
/- Simultaneously move every designated transcendental label over a fixed field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {D:Diff S} {E:Diff T}

theorem gen_both (S:K→Prop) (l:List K) (x:K) : Gen (Gen S l) [x]=Gen S (x::l) := by
  funext z
  apply propext
  constructor
  · exact fun w=>Gen.into (Gen.base S (x::l)) (Gen.down (.self S) (List.subset_cons_of_subset x (List.Subset.refl l)))
      (b:=[x]) (fun _ h=>Gen.has _ (by simp at h; simp [h])) w
  · apply Gen.into (Gen.base _ _) (fun _ e=>Gen.sub _ _ (Gen.sub _ _ e))
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · exact Gen.has _ (by simp [e])
    exact Gen.sub _ _ (Gen.has _ e)

theorem grow (c:Unramified K) (s:Base S) (D:Diff S) (l:List K) :
    ∃E:Diff (Gen S l),Keeps D E := by
  induction l with
  | nil=>
    have a : Gen S []=S := by
      funext z
      exact propext ⟨fun h=>Gen.into (b:=[]) s (.self _) (by simp) h,fun h=>Gen.sub _ _ h⟩
    rw [a];exact ⟨D,fun _ _=>rfl⟩
  | cons x l ih=>
    rw [←gen_both]
    obtain ⟨D',j⟩:=ih
    have t:=Gen.base S l
    have a:∃w,Gen (Gen S l) [x] w ∧ Sound D' x w:=by
      by_cases k:Dep (Gen S l) x
      · exact temporal D' c t k
      exact ⟨0,(Gen.base _ _).zero,independent _ t k _⟩
    obtain ⟨_,w,ok⟩:=a
    obtain ⟨F,p,_⟩:=extend_one t w ok
    exact ⟨F,fun _ u=>(p (Gen.sub _ _ u)).trans (j u)⟩

theorem move_one (c:Unramified K) (s:Base S) (h:¬Dep S x) (m:x∈l) :
    ∃D:Diff (Gen S l), (∀y,S y→D.fn y=0) ∧ D.fn x=1 := by
  obtain ⟨D,k,t⟩:=extend_one s (Gen.base S [x]).one (independent (idle s) s h _)
  obtain ⟨E,p⟩:=grow c (Gen.base _ _) D l
  have eq:Gen S l=Gen (Gen S [x]) l:=by
    funext z
    refine propext ⟨fun h=>Gen.down (Gen.sub _ _) (List.Subset.refl _) h,?_⟩
    exact fun h=>Gen.into (Gen.base _ _) (Gen.down (.self _) (by
      intro a h
      rw [List.mem_singleton.mp h]
      exact m)) (fun _ a=>Gen.has _ a) h
  rw [eq]
  exact ⟨E,fun _ u=>(p (Gen.sub _ _ u)).trans (k u),(p (Gen.has _ (by simp))).trans t⟩

def mix (s:Base S) (D E:Diff S) (t:S a) : Diff S where
  fn x := D.fn x + a * E.fn x
  val h:=s.add (D.val h) (s.mul t (E.val h))
  sub u v:=by rw [D.sub u v,E.sub u v];grind
  mul u v:=by rw [D.mul u v,E.mul u v];grind

theorem Unramified.ne (c:Unramified K) (l:m<n) : (m:K)≠(n:K):=by
  have t:=c (n-m) (by omega)
  have e:(n:K)=((n-m:Nat):K)+m:=by
    rw [←Semiring.natCast_add,show n-m+m=n by omega]
  grind

theorem Unramified.aside (c:Unramified K) (h:x≠0 ∨ y≠0) :
    free.p (fun n=>x+(n:K)*y≠0) := by
  by_cases e:∃n:Nat,x+(n:K)*y=0
  · obtain ⟨m,e⟩:=e
    refine free.tails ⟨m+1,?_⟩
    intro n l
    have:=c.ne (m:=m) (n:=n) l
    grind
  exact free.all (fun n a=>e ⟨n,a⟩)

theorem quiver (c:Unramified K) (s:Base S) (i:r⊆l) (o:∀x∈r,¬Dep S x) :
    ∃D:Diff (Gen S l),(∀y,S y→D.fn y=0) ∧ ∀x∈r,D.fn x≠0 := by
  induction r with
  | nil=>exact ⟨idle (Gen.base _ _),by simp [idle]⟩
  | cons x r ih=>
    obtain ⟨D,p,w⟩:=ih (fun _ h=>i (List.mem_cons_of_mem _ h))
      (fun _ h=>o _ (List.mem_cons_of_mem _ h))
    obtain ⟨E,u,e⟩:=move_one (x:=x) c s (o x (by simp)) (i (by simp))
    have a:=free.every (x::r) (fun n y=>D.fn y+(n:K)*E.fn y≠0) (by
      intro y hy
      apply c.aside
      rcases List.mem_cons.mp hy with rfl|j
      · right;grind
      exact .inl (w _ j))
    obtain ⟨n,m⟩:=Ultra.exists_at a
    let b:=Gen.base S l
    refine ⟨mix b D E (natural b n),?_,m⟩
    intro z h
    simp only [mix,p z h,u z h,Semiring.mul_zero,Semiring.add_zero]

end
end Aperture101.Motion

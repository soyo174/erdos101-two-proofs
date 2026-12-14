import ApertureBlends101
/- Persistence of linear disjointness after moving any right variables into the base. -/
namespace Aperture101.Meridian
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {S F G T R U:K→Prop} {l r d:List K}
    {a x c y z w v p t:K}

theorem pull_row (h:Span S ((d.map (fun t=>x*t))++r) y) :
    ∃u,Span S d u ∧ Span S r (y-x*u) := by
  induction h with
  | zero=>exact ⟨0,.zero,by rw [Semiring.mul_zero];exact .sub .zero .zero⟩
  | @use z a=>
    rcases List.mem_append.mp a with e|e
    · obtain ⟨u,i,rfl⟩:=List.mem_map.mp e
      exact ⟨u,.use i,by rw [show x*u-x*u=0 by grind];exact .zero⟩
    exact ⟨0,.zero,by rw [Semiring.mul_zero];exact .sub (.use e) .zero⟩
  | @sub z w _ _ ih jh=>
    obtain ⟨u,h,a⟩:=ih
    obtain ⟨v,g,b⟩:=jh
    exact ⟨u-v,h.sub g,by rw [show z-w-x*(u-v)=(z-x*u)-(w-x*v) by grind];exact a.sub b⟩
  | @smul z w t _ ih=>
    obtain ⟨u,h,a⟩:=ih
    exact ⟨w*u,h.smul t,by rw [show w*z-x*(w*u)=w*(z-x*u) by grind];exact a.smul t⟩

theorem unmix (a:Unlinked S F G) (f:Base F) (g:Base G) (t:Base T)
    (sf:Below S F) (st:Below S T) (tg:Below T G)
    (b:G x) (r₀:∀y∈r,Span T l y) (r₁:∀y∈l,G y)
    (w:∀y∈d,T y) (u:Span F d c)
    (ne:c≠0) (v:Span F r (c*x)) :
    Span T l x := by
  induction d with
  | nil=>exact False.elim (ne (span_empty u))
  | cons p d ih=>
    have b₀:T p:=w _ (List.mem_cons_self ..)
    have i:∀y∈d,T y:=fun _ e=>w _ (List.mem_cons_of_mem _ e)
    by_cases small:Span F d c
    · exact ih i small
    have no : ¬Span F d p := by
      intro j
      apply small
      apply Drift.transfer u
      intro y e
      rcases List.mem_cons.mp e with rfl|e
      · exact j
      exact .use e
    have e:=pivot f u small
    let B:=d.map (fun z=>x*z)++r
    have old:Span F B (x*p) := by
      apply Drift.transfer (e.shift x)
      intro y h
      rw [List.map_cons] at h
      rcases List.mem_cons.mp h with eq|h
      · rw [eq,CommSemiring.mul_comm]
        exact v.extend (List.subset_append_right ..)
      exact .use (List.mem_append_left _ h)
    have gen:∀z∈B,G z:=by
      intro z h
      rcases List.mem_append.mp h with e|e
      · obtain ⟨y,m,rfl⟩:=List.mem_map.mp e
        exact g.mul b (tg (i _ m))
      exact Drift.flat g r₁ (r₀ _ e) tg
    obtain ⟨u,j,h⟩:=pull_row (d:=d) (r:=r) (x:=x) (a B gen _ (g.mul b (tg b₀)) old)
    have pos:p-u≠0:=by
      intro eq
      rw [show p=u by grind] at no
      exact no (sf.jump j)
    have sm : T (p-u):=t.sub b₀ (Drift.flat t i j st)
    have abs : Span T l (x*p-x*u):=Drift.transfer (st.jump h) r₀
    have e:=abs.smul (t.inv sm pos)
    rw [show x*p-x*u=(p-u)*x by grind,←Semiring.mul_assoc,Field.inv_mul_cancel pos,
      Semiring.one_mul] at e
    exact e

theorem Unlinked.extendBase (a:Unlinked S F G) (f:Base F) (g:Base G)
    (sf:Below S F) (sg:Below S G) (h:∀y∈d,G y) :
    Unlinked (Gen S d) (Gen F d) G := by
  let T:=Gen S d
  have t:=Gen.base S d
  have tg:Below T G:=Gen.into g sg h
  have link:Below (Gen F d) (mixedFrac F T):=
    Gen.into (mixed_base t) (mixed_left t) (fun _ e=>mixed_right t (Gen.has S e))
  intro l m x b u
  obtain ⟨c,n,⟨w,p,q⟩,⟨r,j,v⟩⟩:=mixed_clear t (link.jump u)
  exact unmix a f g t sf (Gen.sub _ _) tg b j m p q n v

theorem Unlinked.down (a:Unlinked S F G) (g:Base G) (h:G x) (u:Dep F x) : Dep S x := by
  obtain ⟨n,v⟩:=u
  refine ⟨n,a _ ?_ _ (power_in g h _) v⟩
  intro y m
  obtain ⟨k,_,rfl⟩:=powers_in.mp m
  exact power_in g h k

theorem Unlinked.liftFree (a:Unlinked S F G) (f:Base F) (g:Base G)
    (sf:Below S F) (sg:Below S G) (h:∀y∈d,G y)
    (free:Free S d) : Free F d := by
  induction free generalizing F with
  | nil=>exact .nil
  | @cons T u l nd _ ih=>
    have e:=h u (List.mem_cons_self ..)
    have q:=a.extendBase (d:=[u]) f g sf sg (by simpa using e)
    refine .cons (fun k=>nd (a.down g e k)) ?_
    exact ih q (Gen.base _ _) (Gen.into (Gen.base _ _)
      (fun _ z=>Gen.sub _ _ (sf z)) (fun _ b=>Gen.has F b))
      (Gen.into g sg (by simpa using e)) (fun _ p=>h _ (List.mem_cons_of_mem _ p))

theorem freeFrom (h:Free F d) (e:Below S F) : Free S d := by
  induction h generalizing S with
  | nil=>exact .nil
  | @cons R x l a _ ih=>
    refine .cons (fun u=>a (u.lift e)) (ih ?_)
    exact Gen.into (Gen.base _ _) (fun _ c=>Gen.sub _ _ (e c)) (fun _ m=>Gen.has _ m)

theorem freeOver (h:Free S l) (b:Base F) (e:Below S F) (m:∀t∈l,F t) (u:Free F r) :
    Free S (l++r) := by
  induction h with
  | nil=>exact freeFrom u e
  | @cons R x d a _ ih=>
    have y:=m _ (List.mem_cons_self ..)
    exact .cons a (ih (Gen.into b e (by simpa using y))
      (fun _ h=>m _ (List.mem_cons_of_mem _ h)))

theorem Unlinked.independent (a:Unlinked S F G) (f:Base F) (g:Base G)
    (sf:Below S F) (sg:Below S G) (s:∀y∈l,F y) (h:∀y∈r,G y)
    (u:Free S l) (v:Free S r) : Free S (l++r) :=
  freeOver u f sf s (a.liftFree f g sf sg h v)

end
end Aperture101.Meridian

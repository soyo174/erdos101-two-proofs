import AperturePowers101
/- Clear the coefficients of a univariate dependence, reverse the variables,
   and compare top powers. All degrees may depend on the actual field. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {x y z u v a c : K} {b l r p q : List K}
  {S T U W : K→Prop} {d k m n : Nat}


def Rational (S : K→Prop) (b : List K) (x : K) := ∃d, Tin S b d x

theorem rational_in (S : K→Prop) (b : List K) : Below S (Rational S b) := by
  intro x h
  refine ⟨0,1,by grind,.use (crate_one _ _),?_⟩
  rw [Semiring.one_mul,←Semiring.mul_one x]
  exact .smul h (.use (crate_one _ _))

theorem rational_base (s : Base S) (b : List K) : Base (Rational S b) := by
  refine ⟨rational_in S b s.zero,rational_in S b s.one,?_,?_,?_⟩
  · rintro _ _ ⟨_,u⟩ ⟨_,v⟩; exact ⟨_,u.sub v⟩
  · rintro _ _ ⟨_,u⟩ ⟨_,v⟩; exact ⟨_,u.mul v⟩
  · rintro _ ⟨_,u⟩ p; exact ⟨_,u.inv p⟩

theorem denom (s : Base S) (v : ∀x∈r,Gen S b x) :
    ∃d,∀x∈r, Tin S b d x := by
  induction r with
  | nil => exact ⟨0,by simp⟩
  | cons y r ih =>
    obtain ⟨d,h⟩ := ih (fun x a=>v _ (List.mem_cons_of_mem _ a))
    have f : Rational S b y :=
      v _ (by simp) _ (rational_base s b) (rational_in _ _) (fun _ a=>⟨1,Tin.var a⟩)
    obtain ⟨m,g⟩ := f
    refine ⟨m+d,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact g.bump (by omega)
    · exact (h _ e).bump (by omega)

theorem mul_in : x∈times b r ↔ ∃y∈b, ∃z∈r, y*z=x := by
  simp only [times,List.mem_flatMap,List.mem_map]

theorem flatten (S : K→Prop) (t : Base T) (h : Span T l x) :
    ∃r, (∀y∈r,T y) ∧ Span S (times r l) x := by
  induction h with
  | zero => exact ⟨[],by simp,.zero⟩
  | @use x e => exact ⟨[1],fun _ h=>by rw [List.mem_singleton.mp h];exact t.one,
      .use (mul_in.mpr ⟨1,by simp,x,e,by grind⟩)⟩
  | sub _ _ a b =>
    obtain ⟨r,hr,p⟩ := a
    obtain ⟨u,hu,q⟩ := b
    refine ⟨r++u,fun _ h=>(List.mem_append.mp h).elim (hr _) (hu _),.sub (p.extend ?_) (q.extend ?_)⟩
    · intro v hv
      obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp hv
      exact mul_in.mpr ⟨i,List.mem_append.mpr (.inl hi),j,hj,rfl⟩
    · intro v hv
      obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp hv
      exact mul_in.mpr ⟨i,List.mem_append.mpr (.inr hi),j,hj,rfl⟩
  | @smul v c t' _ a =>
    obtain ⟨r,hr,p⟩ := a
    refine ⟨r.map (fun i=>c*i),?_,(p.shift c).extend ?_⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy;exact t.mul t' (hr _ hz)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp hz
      exact mul_in.mpr ⟨c*i,List.mem_map_of_mem hi,j,hj,by grind⟩

theorem clear_ratios (s : Base S) (h : Span (Gen S [y]) b x) :
    ∃n,∃u:K, u≠0 ∧ Span S (powers y n) u ∧ Span S (times (powers y n) b) (u*x) := by
  obtain ⟨r,v,w⟩ := flatten S (Gen.base _ _) h
  obtain ⟨d,m⟩ := denom s v
  obtain ⟨u,p,q,rq⟩ := Tin.common m
  have sub : crate (r.length*d) [y] ⊆ powers y (r.length*d+1) := by
    intro z hz
    obtain ⟨j,jd,t,ht,rfl⟩ := crate_at.mp hz
    rw [show t=1 by simpa [crate] using ht,Semiring.mul_one]
    exact powers_in.mpr ⟨j,by omega,rfl⟩
  refine ⟨_,u,p,q.extend sub,transfer (w.shift u) ?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp ht
  rw [←Semiring.mul_assoc]
  exact ((rq i hi).extend sub).prod (.use hj)


theorem isolate_times (h : Span S (times (x::l) b) y) :
    ∃a, Span S b a ∧ Span S (times l b) (y-x*a) := by
  induction h with
  | zero => exact ⟨0,.zero,by rw [Semiring.mul_zero];exact .sub .zero .zero⟩
  | use e =>
    obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp e
    rcases List.mem_cons.mp hi with rfl|i'
    · exact ⟨j,.use hj,by rw [show i*j-i*j=0 by grind];exact .zero⟩
    · exact ⟨0,.zero,by rw [show i*j-x*0=i*j by grind];exact .use (mul_in.mpr ⟨_,i',_,hj,rfl⟩)⟩
  | @sub c d _ _ i j =>
    obtain ⟨a,h,w⟩ := i
    obtain ⟨b,k,z⟩ := j
    exact ⟨a-b,.sub h k,by rw [show c-d-x*(a-b)=(c-x*a)-(d-x*b) by grind];exact .sub w z⟩
  | @smul c d e _ i =>
    obtain ⟨a,h,w⟩ := i
    exact ⟨d*a,.smul e h,by rw [show d*c-x*(d*a)=d*(c-x*a) by grind];exact .smul e w⟩

theorem times_extract (s : Below S T) (f : ∀i∈b,T i)
    (h : Span S (times l b) x) : Span T l x := by
  refine transfer (s.jump h) ?_
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mul_in.mp hz
  rw [show i*j=j*i by grind]
  exact .smul (f j hj) (.use hi)

theorem no_multiple (s : Base S) (nd : ¬Dep S x) (m : Nat) (c : S a)
    (h : Span S (powers x m) (a*x^m)) : a=0 := by
  apply Classical.byContradiction
  intro bad
  have u := Span.smul (s.inv c bad) h
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel bad,Semiring.one_mul] at u
  exact nd ⟨m,u⟩

theorem peel (s : Base S) (ind : ¬Dep S x) (ext : ¬Dep (Gen S [x]) y)
    (m n : Nat) (a : Span S (powers y n) u)
    (h : Span S (times (powers y n) (powers x m)) (u*x^m)) : u=0 := by
  have t := Gen.base S [x]
  have g := Gen.has S (by simp : x∈[x])
  have inx : ∀w∈powers x m, Gen S [x] w := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := powers_in.mp hw
    exact power_in t g j
  induction n with
  | zero => exact span_empty a
  | succ n ih =>
    rw [powers] at a h
    obtain ⟨c,hc,d⟩ := isolate s a
    obtain ⟨v,hv,q⟩ := isolate_times h
    have v' := flat t inx hv (Gen.sub _ _)
    have e := times_extract (Gen.sub _ _) inx q
    have m' := Span.smul (power_in t g m) ((Gen.sub _ _).jump d)
    have r := e.sub m'
    rw [show u*x^m-y^n*v-x^m*(u-c*y^n)=(c*x^m-v)*y^n by grind] at r
    have z := no_multiple t ext n (t.sub (t.mul (Gen.sub _ _ hc) (power_in t g m)) v') r
    have eq : c*x^m=v := by grind
    have c0 := no_multiple s ind m hc (by rw [eq];exact hv)
    have v0 : v=0 := by grind
    rw [show u-c*y^n=u by grind] at d
    rw [show u*x^m-y^n*v=u*x^m by grind] at q
    exact ih d q

theorem reverse (s : Base S) (ind : ¬Dep S x) (dep : Dep (Gen S [y]) x) :
    Dep (Gen S [x]) y := by
  obtain ⟨m,h⟩ := dep
  obtain ⟨n,u,nz,a,v⟩ := clear_ratios s h
  exact Classical.byContradiction fun ext=>nz (peel s ind ext m n a v)

end
end Aperture101.Drift

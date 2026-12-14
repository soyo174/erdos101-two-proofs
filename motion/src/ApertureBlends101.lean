import ApertureShare101
/- Field joins using finite mixed spans, without any choice of an algebraic basis. -/
namespace Aperture101.Meridian
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {K:Type} [Field K] {S F G T R U:K→Prop} {l r d:List K}
    {a x c y z w v p t:K}

def mixedSpan (F T:K→Prop) (x:K) := ∃d:List K,(∀t∈d,T t) ∧ Span F d x

theorem mixed_entry (F:K→Prop) (h:T x) : mixedSpan F T x :=
  ⟨[x],by simpa using h,Span.use (by simp)⟩

theorem mixed_sub (u:mixedSpan F T x) (v:mixedSpan F T y) : mixedSpan F T (x-y) := by
  obtain ⟨a,m,l⟩:=u
  obtain ⟨b,n,r⟩:=v
  refine ⟨a++b,?_,.sub (l.extend (List.subset_append_left ..))
    (r.extend (List.subset_append_right ..))⟩
  intro w h
  rcases List.mem_append.mp h with e|e
  · exact m _ e
  exact n _ e

theorem mixed_times (h:∀x,T x→∀y,R y→U (x*y)) (u:mixedSpan F T x) (v:mixedSpan F R y) :
    mixedSpan F U (x*y) := by
  obtain ⟨a,m,l⟩:=u
  obtain ⟨b,n,r⟩:=v
  refine ⟨times a b,?_,l.prod r⟩
  intro z o
  obtain ⟨x,s,w⟩:=List.mem_flatMap.mp o
  obtain ⟨y,p,rfl⟩:=List.mem_map.mp w
  exact h _ (m _ s) _ (n _ p)

theorem mixed_product (t:Base T) (u:mixedSpan F T x) (v:mixedSpan F T y) :
    mixedSpan F T (x*y) :=
  mixed_times (fun _ i _ j=>t.mul i j) u v

theorem mixed_scaled (u:mixedSpan F T x) (v:mixedSpan F (Span T l) y) :
    mixedSpan F (Span T l) (x*y) :=
  mixed_times (fun _ i _ j=>j.smul i) u v

def mixedFrac (F T:K→Prop) (x:K) :=
  ∃u,u≠0 ∧ mixedSpan F T u ∧ mixedSpan F T (u*x)

theorem mixed_in (t:Base T) (a:mixedSpan F T x) : mixedFrac F T x :=
  ⟨1,by grind,mixed_entry _ t.one,by rw [Semiring.one_mul];exact a⟩

theorem mixed_left (t:Base T) : Below F (mixedFrac F T) := by
  intro x p
  apply mixed_in t
  exact ⟨[1],by simpa using t.one,by simpa only [Semiring.mul_one] using
    (Span.smul p (.use (by simp):Span F [1] 1))⟩

theorem mixed_right (t:Base T) : Below T (mixedFrac F T) :=
  fun _ x=>mixed_in t (mixed_entry _ x)

theorem mixed_base (t:Base T) : Base (mixedFrac F T) := by
  refine ⟨mixed_right t t.zero,mixed_right t t.one,?_,?_,?_⟩
  · rintro x y ⟨p,h,e,s⟩ ⟨q,u,v,w⟩
    refine ⟨p*q,by grind,mixed_product t e v,?_⟩
    rw [show p*q*(x-y)=q*(p*x)-p*(q*y) by grind]
    exact mixed_sub (mixed_product t v s) (mixed_product t e w)
  · rintro x y ⟨p,h,e,s⟩ ⟨q,u,v,w⟩
    refine ⟨p*q,by grind,mixed_product t e v,?_⟩
    rw [show p*q*(x*y)=p*x*(q*y) by grind]
    exact mixed_product t s w
  rintro x ⟨p,h,e,s⟩ n
  refine ⟨p*x,by grind,s,?_⟩
  have:=Field.inv_mul_cancel n
  rwa [show p*x*x⁻¹=p by grind]

theorem mixed_clear (t:Base T) (a:Span (mixedFrac F T) l x) :
    ∃u,u≠0 ∧ mixedSpan F T u ∧ mixedSpan F (Span T l) (u*x) := by
  induction a with
  | zero=>exact ⟨1,by grind,mixed_entry _ t.one,by
    rw [Semiring.one_mul];exact mixed_entry _ .zero⟩
  | use h=>exact ⟨1,by grind,mixed_entry _ t.one,by
    rw [Semiring.one_mul];exact mixed_entry _ (.use h)⟩
  | @sub a b _ _ ih jh=>
    obtain ⟨p,h,e,s⟩:=ih
    obtain ⟨q,u,v,w⟩:=jh
    refine ⟨p*q,by grind,mixed_product t e v,?_⟩
    rw [show p*q*(a-b)=q*(p*a)-p*(q*b) by grind]
    exact mixed_sub (mixed_scaled v s) (mixed_scaled e w)
  | @smul a b h _ ih=>
    obtain ⟨p,l,e,s⟩:=ih
    obtain ⟨q,u,v,w⟩:=h
    refine ⟨p*q,by grind,mixed_product t e v,?_⟩
    rw [show p*q*(b*a)=q*b*(p*a) by grind]
    exact mixed_scaled w s

end
end Aperture101.Meridian

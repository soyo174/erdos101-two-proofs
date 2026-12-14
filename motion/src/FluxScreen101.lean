import FluxAim101
import ApertureSolstice101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
attribute [local instance] Ring.intCast Semiring.natCast
variable {T S:K→Prop} {b₀ c₀ k:K} {f g:K×K→K} {F G:K→K}

open Glint Germ

theorem unbounded (h:Unramified K) (l:List K): ∃n:Nat,(n:K)∉l:=by
  obtain ⟨n,c⟩:=Ultra.exists_at (free.every l (fun n i=>i≠(n:K)) (by
    intro i _
    by_cases a:∃m:Nat,i=(m:K)
    · obtain ⟨m,rfl⟩:=a
      exact free.tails ⟨m+1,fun n k=>h.ne (show m<n by omega)⟩
    exact free.all (fun n t=>a ⟨n,t⟩)))
  exact ⟨n,fun m=>c _ m rfl⟩

theorem axis (h:Unramified K) (m:Unary S F) (n:∀i:Nat,F (i:K)=0):
    ∀x,F x=0:=by
  obtain ⟨k,u⟩:=m
  obtain ⟨c,r⟩:=from_degree u ()
  have g:∀i<k,c i=0:=by
    intro i l
    apply Classical.byContradiction
    intro b
    obtain ⟨v,_,e⟩:=few_roots ⟨i,l,b⟩
    obtain ⟨j,f⟩:=unbounded h v
    exact f (e _ ((r _).symm.trans (n j)))
  exact fun z=>(r z).trans (stripe_zero g _)

theorem args (m:Coeff T f) (s:Base T) (p:Unary T F) (q:Unary T G):
    Unary T (fun z=>f (F z,G z)):=by
  induction m with
  | lit u=>exact .const u
  | fst=>exact p
  | snd=>exact q
  | sub _ _ a b=>exact (unary s).sub a b
  | mul _ _ a b=>exact (unary s).mul a b

theorem on_base (m:Coeff T f) (s:Base T) (hx:T x) (hy:T y):T (f (x,y)):=by
  induction m with
  | lit u=>exact u
  | fst=>exact hx
  | snd=>exact hy
  | sub _ _ a b=>exact s.sub a b
  | mul _ _ a b=>exact s.mul a b

theorem field_zero (h:Unramified K) (m:Coeff T f) (s:Base T)
    (u:∀x y,T x→T y→f (x,y)=0):∀x y,f (x,y)=0:=by
  have a (x:K) (hx:T x) : ∀y,f (x,y)=0:=
    axis h (args m s (.const hx) (.variableZ s)) (fun n=>u _ _ hx (natural s n))
  let U:K→Prop:=fun _=>True
  have r:Base U:=⟨trivial,trivial,fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial⟩
  have d:Coeff U f:=include_coeff m (fun _ _=>trivial)
  exact fun x y=>axis h (args d r (.variableZ r) (.const (show U y from trivial)))
    (fun n=>a _ (natural s n) y) x

def Origin (T:K→Prop) (f g:K×K→K):Prop:=∃c u v:K,T c∧T u∧T v∧
  (c≠0∨u≠0∨v≠0)∧∀z w:K,(c*z+u)*f (z,w)=(c*w+v)*g (z,w)

theorem constant_ray (h:Unramified K) (s:Base T) (m:Coeff T f) (n:Coeff T g)
    (dx:T x) (dy:T y) (ng:g (x,y)≠0)
    (p:∀u v,T u→T v→f (u,v)*g (x,y)=g (u,v)*f (x,y)):Origin T f g:=by
  have b:=on_base m s dx dy
  have c:=on_base n s dx dy
  have z:=field_zero h ((m.mul (.lit c)).sub (n.mul (.lit b))) s (by
    intro u v i j;change f (u,v)*g (x,y)-g (u,v)*f (x,y)=0;rw [p _ _ i j];grind)
  exact ⟨0,_,_,s.zero,c,b,.inr (.inl ng),fun u v=>by have a:=z u v;grind⟩

end
end Array101.Flux
#print axioms Array101.Flux.field_zero
#print axioms Array101.Flux.constant_ray

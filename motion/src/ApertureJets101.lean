import ApertureCoffer101
import RillVault101
/- Affine two-jet incidence with one fixed corner. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

structure Jet (K:Type) where
  dx:K
  dy:K
  ax:K
  ay:K

def Foot (s m a c x:K) (P:Jet K) :=
  P.dx≠0 ∧ P.dy=s*P.dx+m*(x-c) ∧
    P.ay=s*P.ax+2*m*P.dx+a*(x-c)

def Flex (k:Nat) (e:Quad V) (g:V→K) (s:K) (J:V→Jet K) :=
  ∃m a:K,∀i:Role, i≠.D → Foot s m a (g (pick k .D e)) (g (pick k i e)) (J (pick k i e))

def Movable (k:Nat) (t:List (Quad V)) (g:V→K) (w:Quad V→K×K) :=
  ∃J:V→Jet K,∀e∈t,Flex k e g (w e).1 J

def jet (D:Diff S) (x y:K) : Jet K := ⟨D.fn x,D.fn y,D.fn (D.fn x),D.fn (D.fn y)⟩

theorem control (D:Diff S) (s:Base S) (dx:D.fn x≠0)
    (sx:S x) (sc:S c) (su:S u) (sv:S v)
    (p:y=u*x+v) (q:z=u*c+v) (c₀:D.fn c=0) (z₀:D.fn z=0):
    Foot u (D.fn u) (D.fn (D.fn u)) c x (jet D x y) := by
  have d₀:=D.zero s
  rw [q,D.add s (s.mul su sc) sv,D.mul su sc,c₀] at z₀
  have t:D.fn v=0-D.fn u*c:=by grind
  have dt:=congrArg D.fn t
  rw [D.sub s.zero (s.mul (D.val su) sc),D.mul (D.val su) sc,c₀,d₀] at dt
  have vx:D.fn y=u*D.fn x+D.fn u*(x-c):=by
    rw [p,D.add s (s.mul su sx) sv,D.mul su sx,t];grind
  have dv:=congrArg D.fn vx
  rw [D.add s (s.mul su (D.val sx)) (s.mul (D.val su) (s.sub sx sc)),
    D.mul su (D.val sx),D.mul (D.val su) (s.sub sx sc),D.sub sx sc,c₀] at dv
  exact ⟨dx,vx,by simp only [jet];grind⟩

def angles (k:Nat) (t:List (Quad V)) (g:V→K) :=
  t.flatMap fun e=>[g (pick k .A e),g (pick k .B e),g (pick k .C e)]

omit [Field K] in
theorem placed (m:e'∈t) (a:i'≠.D) (g:V→K) : g (pick k i' e')∈angles k t g := by
  apply List.mem_flatMap.mpr
  refine ⟨e',m,?_⟩
  cases i' <;> simp_all

theorem launch (c:Unramified K) (s:Base S)
    (line:∀e∈t,∀i,h (pick k i e)=(w' e).1*g (pick k i e)+(w' e).2)
    (fixed:∀e∈t,S (g (pick k .D e)) ∧ S (h (pick k .D e)))
    (open₀:∀e∈t,∀i,i≠.D → ¬Dep S (g (pick k i e))) :
    Movable k t g w' := by
  let a:=angles k t g
  let r:=a++(angles k t h++
    (t.map (fun e=>(w' e).1)++t.map (fun e=>(w' e).2)))
  have sub:a⊆r:=fun _ z=>List.mem_append_left _ z
  have f:∀x∈a,¬Dep S x:=by
    intro x hx
    obtain ⟨e,m,u⟩:=List.mem_flatMap.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl
    · exact open₀ _ m .A (by simp)
    · exact open₀ _ m .B (by simp)
    exact open₀ _ m .C (by simp)
  obtain ⟨D,p,w⟩:=quiver c s sub f
  refine ⟨fun i=>jet D (g i) (h i),?_⟩
  intro e m
  refine ⟨D.fn (w' e).1,D.fn (D.fn (w' e).1),?_⟩
  intro i hi
  obtain ⟨fx,fy⟩:=fixed _ m
  have o:=placed (k:=k) m hi g
  exact control D (Gen.base _ _) (w _ o) (Gen.has _ (sub o)) (Gen.sub _ _ fx)
    (Gen.has _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem m))))) (Gen.has _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)))))
    (line e m i) (line e m .D) (p _ fx) (p _ fy)

def cross (x y a b:K) := x*b-y*a

def pair (x y:K) (U:Jet K) (z w:K) (V:Jet K) :=
  let r:=z-x
  let s:=w-y
  cross r s U.dx U.dy*cross r s V.ax V.ay -
  cross r s V.dx V.dy*cross r s U.ax U.ay +
  2*cross U.dx U.dy V.dx V.dy*(cross r s V.dx V.dy-cross r s U.dx U.dy)

theorem opposed {U V:Jet K} {m₀:K}
    (p:y=i*x+j) (q:w=i*z+j) (a:Foot i m₀ d c x U) (b:Foot i m₀ d c z V) :
    pair x y U z w V=0 := by
  unfold pair cross
  obtain ⟨_,r,s⟩:=a
  obtain ⟨_,t,u⟩:=b
  rw [p,q,r,s,t,u]
  grind

theorem Motion_pair {J:V→Jet K}
    (line:∀i,h (pick k i e')=(w' e').1*g (pick k i e')+(w' e').2)
    (p:Flex k e' g (w' e').1 J) {a b:Role} (a₀:a≠.D) (b₀:b≠.D) :
    pair (g (pick k a e')) (h (pick k a e')) (J (pick k a e'))
      (g (pick k b e')) (h (pick k b e')) (J (pick k b e'))=0:=by
  obtain ⟨_,_,f⟩:=p
  exact opposed (line _) (line _) (f a a₀) (f b b₀)

end
end Aperture101.Motion

import ApertureSconce101
/- A projective field plus a single radial displacement gives a genuine scalar lift off tangent lines. -/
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

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

open Array101.Wave (Lift)
variable {f₁ f₂:ChartCoef K} {z':V→K} {C E:Quad V→K}

def radialTest (M:Motor K) (D₀:Diff T) (a b c:K) (x y:K):Prop:=
  (b+c*y)*(D₀.fn x-M.X x y)=(a+c*x)*(D₀.fn y-M.Y x y)
def radialHeight (M:Motor K) (D₀:Diff T) (a b c:K) (x y:K):K:=
  if a+c*x=0 then (D₀.fn y-M.Y x y)*(b+c*y)⁻¹ else
    (D₀.fn x-M.X x y)*(a+c*x)⁻¹
def radialRow (M:Motor K) (D₀:Diff T) (a b c:K) (x y:V→K) (e:Quad V):Prop:=
  ∀o:Role,radialTest M D₀ a b c (x (name o e)) (y (name o e))
def openRay (M:Motor K) (D₀:Diff T) (a b c:K) (x y:V→K) (e:Quad V):Prop:=
  ∀o:Role,let p:=name o e;let z:=radialHeight M D₀ a b c (x p) (y p)
          D₀.fn (x p)=M.X (x p) (y p)+(a+c*x p)*z ∧
          D₀.fn (y p)=M.Y (x p) (y p)+(b+c*y p)*z

def fee (a b c s t:K):=b-s*a+c*t

theorem ray_open (h:radialTest M D₀ a b c x y) (p:y=u*x+v) (l:fee a b c u v≠0):
    D₀.fn x=M.X x y+(a+c*x)*radialHeight M D₀ a b c x y ∧
    D₀.fn y=M.Y x y+(b+c*y)*radialHeight M D₀ a b c x y:=by
  unfold radialTest at h
  unfold fee at l
  unfold radialHeight
  split
  · have e:b+c*y≠0:=by grind
    grind
  grind

theorem ray_line (b₀:Base T) (i₁:T u) (i₂:T v) (j:T x) (p:y=u*x+v)
    (h:D₀.fn x=M.X x y+(a+c*x)*z) (q:D₀.fn y=M.Y x y+(b+c*y)*z)
    (l:fee a b c u v≠0):
    z=((D₀.fn u-M.m₀ u v)*(fee a b c u v)⁻¹)*x+
      (D₀.fn v-M.b₀ u v)*(fee a b c u v)⁻¹:=by
  have d:=(Array101.Bird.derivative D₀ b₀ i₁ i₂ j p).1
  have r:=M.first p
  have e:fee a b c u v*z=(D₀.fn u-M.m₀ u v)*x+(D₀.fn v-M.b₀ u v):=by
    unfold fee;grind
  grind

def Motor.change (M:Motor K) (a b c l m n:K):Motor K:=
  ⟨M.p+a*n,M.q+b*n,M.a+a*l+c*n,M.b+a*m,M.c+b*l,M.d+b*m+c*n,M.i+c*l,M.j+c*m⟩

theorem Motor.change_apply (M:Motor K) (a b c l m n x y:K):
    (M.change a b c l m n).X x y=M.X x y+(a+c*x)*(l*x+m*y+n) ∧
    (M.change a b c l m n).Y x y=M.Y x y+(b+c*y)*(l*x+m*y+n):=by
  unfold Motor.change Motor.X Motor.Y Array101.Pearl.xfield Array101.Pearl.yfield
  dsimp
  grind

theorem ray_full {A:Type} {l:List A} {p:A→Prop} (h:∀e∈l,p e):
    count l p=l.length:=by
  unfold count
  rw [List.filter_eq_self.mpr (fun e he=>_root_.decide_eq_true (h _ he))]

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem ray_sift (R:K) (D:Nat):
    ∃N, 0<N ∧ ∀{s:List V} {t:List (Quad V)} {g h:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {M:Motor K} {a b c:K},
      N≤s.length→Raw s t g h w R→s.length^2≤D*t.length→Base T→
      (∀i∈s,T (g i)∧T (h i))→(a≠0∨b≠0∨c≠0)→
      (∀e∈t,radialRow M D₀ a b c g h e)→
      ∃l,l.Sublist t ∧ s.length^2≤(2*D)*l.length ∧ (∀e∈l,openRay M D₀ a b c g h e) ∧
        ∃C E:Quad V→K,Lift l g (fun i=>radialHeight M D₀ a b c (g i) (h i)) C E:=by
  obtain ⟨N,p,block⟩:=Array101.Pearl.tangents V R D 2 0
  refine ⟨N,p,?_⟩
  intro s t g h w T D₀ M a b c high r den B ins live radial
  let bad:=Array101.Pearl.tangent 0 g h w a b c 0 0 c 0 0
  let l:=Array101.Hol.select t (fun e=>¬bad e)
  have loss:2*count t bad≤t.length:=block r den high a b c 0 0 c 0 0
    (by unfold Array101.Pearl.live;grind)
  have m:t.length≤count t bad+l.length:=by
    have k:=Radar.count_union t (p:=fun _=>True) (q:=bad) (w:=fun e=>¬bad e)
      (fun e _ _=>Classical.em _)
    rw [←ray_full (p:=fun _=>True) (l:=t) (fun _ _=>trivial)]
    exact k
  have money:s.length^2≤2*D*l.length:=Nat.le_trans den (Nat.le_trans
    (Nat.mul_le_mul_left D (show t.length≤2*l.length by omega)) (Nat.le_of_eq (by grind)))
  have safe:∀e∈l,fee a b c (w e).1 (w e).2≠0:=by
    intro e me q
    obtain ⟨a₀,j⟩:=Array101.Abel.selected.mp me
    have x:=r.sh _ a₀ _ (chosen (spinRole 0 .D) e)
    apply j
    unfold bad Array101.Pearl.tangent Array101.Pearl.xfield Array101.Pearl.yfield pick
    unfold fee at q
    dsimp
    grind
  have sub:l.Sublist t:=List.filter_sublist
  have op:∀e∈l,openRay M D₀ a b c g h e:=by
    intro e me o
    have u:=sub.subset me
    exact ray_open (radial _ u o) (r.sh _ u _ (chosen o e)) (safe _ me)
  refine ⟨l,sub,money,op,fun e=>(D₀.fn (w e).1-M.m₀ (w e).1 (w e).2)*(fee a b c (w e).1 (w e).2)⁻¹,
    fun e=>(D₀.fn (w e).2-M.b₀ (w e).1 (w e).2)*(fee a b c (w e).1 (w e).2)⁻¹,?_⟩
  intro e me o
  have u:=sub.subset me
  have q:=ground_of r B ins e u
  exact ray_line B q.1 q.2 (ins _ (designate r.gr o e u)).1
    (r.sh _ u _ (chosen o e)) (op _ me o).1 (op _ me o).2 (safe _ me)

end
end Aperture101.Motion

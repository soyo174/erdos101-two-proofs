import ApertureBeamWallet101
/- A fixed ordered pair of tickets gives an injective abelian code, on actual weighted physical coordinates. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)
open Aperture101.Burst.Meter (Boards)
open Array101.Palette.Scale (zeta stars)


open Net (rad)
variable {c₀:K}

variable {J J₁ J₂:KeysOf l} {v₁:Dial (Home l)}

open CapViewAD101 (point)
open CapVal101 (XYZ wedge)

structure Ribbon (K:Type) where
  atI:XYZ→K

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Ribbon.ext {x y:Ribbon K} (h:∀i:XYZ,x.atI i=y.atI i):x=y:=by
  cases x;cases y;exact congrArg _ (funext h)

instance : IntModule (Ribbon K) where
  zero:=⟨fun _=>0⟩
  add x y:=⟨fun i=>x.atI i+y.atI i⟩
  neg x:=⟨fun i=> -x.atI i⟩
  sub x y:=⟨fun i=>x.atI i-y.atI i⟩
  nsmul:=⟨fun n x=>⟨fun i=>n • x.atI i⟩⟩
  zsmul:=⟨fun n x=>⟨fun i=>n • x.atI i⟩⟩
  add_zero x:=Ribbon.ext fun i=>AddCommMonoid.add_zero (x.atI i)
  add_comm x y:=Ribbon.ext fun i=>AddCommMonoid.add_comm (x.atI i) (y.atI i)
  add_assoc x y z:=Ribbon.ext fun i=>AddCommMonoid.add_assoc (x.atI i) (y.atI i) (z.atI i)
  neg_add_cancel x:=Ribbon.ext fun i=>AddCommGroup.neg_add_cancel (x.atI i)
  sub_eq_add_neg x y:=Ribbon.ext fun i=>AddCommGroup.sub_eq_add_neg (x.atI i) (y.atI i)
  zero_zsmul x:=Ribbon.ext fun i=>IntModule.zero_zsmul (x.atI i)
  one_zsmul x:=Ribbon.ext fun i=>IntModule.one_zsmul (x.atI i)
  add_zsmul n m x:=Ribbon.ext fun i=>IntModule.add_zsmul n m (x.atI i)
  zsmul_natCast_eq_nsmul n x:=Ribbon.ext fun i=>IntModule.zsmul_natCast_eq_nsmul n (x.atI i)

def ribbon (X Y Z:V→K) (p:V):Ribbon K:=⟨fun i=>Z p*point X Y p i⟩
def stamp (a:K) (X Y Z:V→K) (p:V):Ribbon K:=⟨fun i=>a*(Z p*point X Y p i)⟩

theorem distinct_ribbon (r:Raw s t X Y W R) (z:∀p,Z p≠0)
    (a:p∈s) (h:q∈s) (g:ribbon X Y Z p=ribbon X Y Z q):p=q:=by
  apply Classical.byContradiction
  intro u
  obtain ⟨i,j,o⟩:=r.gr.g.points.distinct _ a _ h u
  have e (k:XYZ):Z p*point X Y p k=Z q*point X Y q k:=
    congrArg (fun y:Ribbon K=>y.atI k) g
  have a₁:=e i
  have a₂:=e j
  have n:=z p
  unfold wedge at o
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_point (r:Shines t X Y W) (i:XYZ):Scalar t X (fun p=>point X Y p i):=by
  by_cases a:i=0
  · simp only [point,a,if_true]
    exact ⟨fun _=>1,fun _=>0,fun _ _ _=>by grind⟩
  by_cases b:i=1
  · simp only [point,if_neg a,if_pos b]
    refine ⟨fun e=>(W e).1,fun e=>(W e).2,?_⟩
    intro e m j
    apply r _ m
    cases j <;> simp [CapRoles101.Quad.Uses,CapBall101.convert,name]
  simp only [point,if_neg a,if_neg b]
  exact scalar_one _ _

def label (X Z:V→K) (e:Quad V):K×K:=
  (charge X Z e.c e.a e.b,charge X Z e.c e.b e.a)

theorem row_ribbon (r:Raw s t X Y W R) (z:∀p,Z p≠0) (m:e∈t):
    stamp (label X Z e).1 X Y Z e.a+stamp (label X Z e).2 X Y Z e.b=ribbon X Y Z e.c:=by
  refine Ribbon.ext fun i=>?_
  exact ((interpolate z (fun _ g=>Hull.distinct r.gp g)).mp (lift_point r.sh i) e m .C).symm


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rerow (r:Raw s t X Y W R) (h:t₁.Sublist t):Raw s t₁ X Y W R:=
  ⟨r.gr.restrict (List.Sublist.refl _) h (fun _ i=>r.gr.g.vertices _ (h.subset i)),r.th,
    fun _ i=>r.sh _ (h.subset i),fun _ i _ j=>r.gp _ (h.subset i) _ (h.subset j),r.bx⟩

theorem stripe (law:NoCode V K) (n:Nat) (np:0<n):∃N:Nat,
    ∀{s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {R:K} {d:K×K},
    Raw s t X Y W R→N<s.length→(∀p,Z p≠0)→
      (∀e∈t,label X Z e=d)→n*t.length<s.length*s.length:=by
  obtain ⟨N,p⟩:=law n np
  refine ⟨N,?_⟩
  intro s t X Y Z W R d r y z h
  refine p (a:=stamp d.1 X Y Z) (b:=stamp d.2 X Y Z) (c:=ribbon X Y Z)
    y r.gr r.th r.sh r.gp ?_ ?_
  · intro e m;rw [←h e m];exact row_ribbon r z m
  intro e m f k g
  exact distinct_ribbon r z (r.gr.g.vertices _ m).2.2.1 (r.gr.g.vertices _ k).2.2.1 g

end Beacon
end
end Aperture101.Motion

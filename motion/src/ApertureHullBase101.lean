import ApertureRivets101
/- Fixed finite marked incidences. The base X, moving slope W' mixed space contains both the displacement and every tilted old mode. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}


namespace Hull
open Compression (Mode Fits reset scale fits_linear)
open Array101.Harp (Scalar)
variable {p:V} {r h:Mode V K} {X' Y' Z Z':V→K} {W':Quad V→K×K}
  {c₀:K} {e:Quad V} {C₀ D₀:Nat→K}


def Seen (s:List V) (t:List (Quad V)):=∀e∈t,∀i:Role,name i e∈s

def Chart (s:List V) (t:List (Quad V)) (X Y:V→K) (W:Quad V→K×K):Prop:=
  Seen s t ∧ Gap Net.dots t X ∧ Net.Shines t X Y W

def Rep (t:List (Quad V)) (X X' Y':V→K) (r:Mode V K) (Z:V→K):Prop:=
  Scalar t X Z ∧ Scalar t X (fun i=>r.u i-X' i*Z i) ∧
  Scalar t X (fun i=>r.v i-Y' i*Z i)

def Full (t:List (Quad V)) (X Y:V→K) (W:Quad V→K×K):Prop:=
  ∀r,Fits t X W r→∃Z,Rep t X X Y r Z

def move (X Y X' Y':V→K):Mode V K:=⟨fun i=>X' i-X i,fun i=>Y' i-Y i⟩

def tilt (X Y X' Y':V→K) (r:Mode V K) (Z:V→K):Mode V K:=
  ⟨fun i=>r.u i+(X' i-X i)*Z i,fun i=>r.v i+(Y' i-Y i)*Z i⟩

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem shine (q:Net.Shines t X Y W) (m:e∈t) (i:Role):
    Y (name i e)=(W e).1*X (name i e)+(W e).2:=by
  apply q e m
  cases i <;> simp [CapRoles101.Quad.Uses,CapBall101.convert,name]

theorem affine {f g:V→K} (p:Scalar t X f) (q:Scalar t X g) (c:K):
    Scalar t X (fun i=>f i+c*g i):=by
  obtain ⟨a,b,p⟩:=p
  obtain ⟨d,j,q⟩:=q
  refine ⟨fun e=>a e+c*d e,fun e=>b e+c*j e,?_⟩
  intro e m i
  have:=p e m i
  have:=q e m i
  grind only

theorem Rep.scale (q:Rep t X X' Y' r Z) (a:K):
    Rep t X X' Y' (Compression.scale r a) (fun i=>a*Z i):=by
  have z:∀f:V→K,Scalar t X f→Scalar t X (fun i=>a*f i):=by
    rintro f ⟨d,j,q⟩
    refine ⟨fun e=>a*d e,fun e=>a*j e,?_⟩
    intro e m i;dsimp;rw [q e m i];grind
  refine ⟨z _ q.1,?_,?_⟩
  · rw [show (fun i=>(Compression.scale r a).u i-X' i*(a*Z i))=
          (fun i=>a*(r.u i-X' i*Z i)) by funext i;unfold Compression.scale;dsimp;grind]
    exact z _ q.2.1
  · rw [show (fun i=>(Compression.scale r a).v i-Y' i*(a*Z i))=
          (fun i=>a*(r.v i-Y' i*Z i)) by funext i;unfold Compression.scale;dsimp;grind]
    exact z _ q.2.2

theorem Rep.adjust (q:Rep t X X Y r Z) (X' Y':V→K):
    Rep t X X' Y' (tilt X Y X' Y' r Z) Z:=by
  refine ⟨q.1,?_,?_⟩
  · rw [show (fun i=>(tilt X Y X' Y' r Z).u i-X' i*Z i)=(fun i=>r.u i-X i*Z i)
        by funext i;unfold tilt;dsimp;grind]
    exact q.2.1
  rw [show (fun i=>(tilt X Y X' Y' r Z).v i-Y' i*Z i)=(fun i=>r.v i-Y i*Z i)
      by funext i;unfold tilt;dsimp;grind]
  exact q.2.2

theorem Rep.combo (q:Rep t X X' Y' r Z) (p:Rep t X X' Y' h Z') (a:K):
    Rep t X X' Y' (reset r h (-a)) (fun i=>Z i+a*Z' i):=by
  refine ⟨affine q.1 p.1 a,?_,?_⟩
  · rw [show (fun i=>(reset r h (-a)).u i-X' i*(Z i+a*Z' i))=
          (fun i=>r.u i-X' i*Z i+a*(h.u i-X' i*Z' i)) by funext i;unfold reset;dsimp;grind]
    exact affine q.2.1 p.2.1 a
  rw [show (fun i=>(reset r h (-a)).v i-Y' i*(Z i+a*Z' i))=
          (fun i=>r.v i-Y' i*Z i+a*(h.v i-Y' i*Z' i)) by funext i;unfold reset;dsimp;grind]
  exact affine q.2.2 p.2.2 a

theorem Rep.nil (t:List (Quad V)) (X X' Y':V→K):
    Rep t X X' Y' ⟨fun _=>0,fun _=>0⟩ (fun _=>0):=by
  have f:Scalar t X (fun _=>0):=by
    refine ⟨fun _=>0,fun _=>0,?_⟩;intro e m i;grind
  have t₁:∀g:V→K,(fun i=>0-g i*0)=(fun _=>0):=by intro g;funext i;grind
  exact ⟨f,by dsimp;rw [t₁];exact f,by dsimp;rw [t₁];exact f⟩

theorem Rep.mixed (q:Rep t X X' Y' r Z) (j:Net.Shines t X' Y' W'):
    Fits t X W' r:=by
  obtain ⟨⟨s,t,z⟩,⟨a,b,p⟩,⟨c,d,h⟩⟩:=q
  refine ⟨fun e=>(c e-(W' e).1*a e+(W' e).2*s e,d e-(W' e).1*b e+(W' e).2*t e),?_⟩
  intro e m i
  have:=p e m i
  have:=h e m i
  have:=z e m i
  have:=shine j m i
  grind only

theorem moving (q:Net.Shines t X Y W) (j:Net.Shines t X' Y' W'):
    Fits t X W' (move X Y X' Y'):=by
  refine ⟨fun e=>((W' e).1-(W e).1,(W' e).2-(W e).2),?_⟩
  intro e m i
  simp only [move]
  have:=shine j m i
  have:=shine q m i
  grind only

end

end Hull
end Ridge
end
end Aperture101.Motion

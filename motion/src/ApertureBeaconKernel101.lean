import ApertureBeaconNames101
/- A single finite algebraic alphabet for the full scalar kernel after pointwise rescaling. -/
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

def Kernel (t:List (Quad V)) (α β:Quad V→Role→K) (f:V→K):Prop:=
  ∀e∈t,∀i:Role,f (name i e)=α e i*f e.a+β e i*f e.b

theorem interpolation {p q r:V} (h:X q-X r≠0) (u v:K):
    u*X p+v=Ratio X p q r*(u*X q+v)+Ratio X p r q*(u*X r+v):=by
  have t:X r-X q≠0:=by grind only
  have a:=Field.inv_mul_cancel h
  have b:=Field.inv_mul_cancel t
  unfold Ratio
  have m:(X r-X q)⁻¹= -(X q-X r)⁻¹:=by grind only
  rw [m]
  grind only

theorem line_value {p q:V} (h:X q-X p≠0) (f:V→K):
    let u:=(f q-f p)*(X q-X p)⁻¹
    let v:=f p-u*X p
    f p=u*X p+v∧f q=u*X q+v:=by
  have:=Field.inv_mul_cancel h
  dsimp only
  grind only

theorem weighted {p q r:V} (z:∀p,Z p≠0) (f:V→K):
    charge X Z p q r * (Z q*f q) = Z p*(Ratio X p q r*f q):=by
  unfold charge
  have:=Field.inv_mul_cancel (z q)
  grind only

theorem interpolate {f:V→K} (z:∀p,Z p≠0) (d:∀e∈t,X e.b-X e.a≠0):
    Scalar t X f ↔ Kernel t
      (fun e i=>charge X Z (name i e) e.a e.b)
      (fun e i=>charge X Z (name i e) e.b e.a)
      (fun p=>Z p*f p):=by
  constructor
  · rintro ⟨S,T,h⟩ e m i
    have a:f e.a=S e*X e.a+T e:=h e m .A
    have b:f e.b=S e*X e.b+T e:=h e m .B
    dsimp only
    rw [weighted z f,weighted z f,h e m i,a,b,
      interpolation (p:=name i e) (d e m) (S e) (T e)]
    grind only
  · intro h
    let S:=fun e:Quad V=>(f e.b-f e.a)*(X e.b-X e.a)⁻¹
    let T:=fun e:Quad V=>f e.a-S e*X e.a
    refine ⟨S,T,?_⟩
    intro e m i
    have g:=h e m i
    obtain ⟨a,b⟩:=line_value (d e m) f
    change f e.a=S e*X e.a+T e at a
    change f e.b=S e*X e.b+T e at b
    rw [weighted z f,weighted z f,a,b] at g
    rw [interpolation (p:=name i e) (d e m) (S e) (T e)]
    have:=Field.inv_mul_cancel (z (name i e))
    grind only

theorem catalogue [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (cp:Supremum K) (M:Nat):
    ∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{V:Type} {s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
    s.length≤M→Hull.Chart s t X Y W→Hull.Full t X Y W→
    ∃Z:V→K,∃α β:Quad V→Role→K,(∀p,Z p≠0) ∧
      (∀e∈t,∀i,α e i∈l∧β e i∈l) ∧
      ∀f:V→K,Scalar t X f ↔ Kernel t α β (fun p=>Z p*f p):=by
  obtain ⟨l,a,k⟩:=fixed cp M
  refine ⟨l,a,?_⟩
  intro V s t X Y W n g h
  obtain ⟨Z,u,v⟩:=k n g.1 g.2.2 h
  refine ⟨Z,fun e i=>charge X Z (name i e) e.a e.b,
    fun e i=>charge X Z (name i e) e.b e.a,u,?_,?_⟩
  · exact fun _ j i=>⟨v _ j i .A .B,v _ j i .B .A⟩
  · exact fun _=>interpolate u (fun _ j=>distinct g.2.1 j)

end Beacon
end
end Aperture101.Motion

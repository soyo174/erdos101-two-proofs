import ApertureFinch101
/- Infinitesimal motion as a packet of homogeneous slopes and intercepts. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}

def phase (E:List (Quad V)) (X U₁ U₂:V→K) (W:Quad V→K×K) (ζ η:Quad V→K):Prop:=
  ∀e∈E,∀i:Role,U₂ (name i e)-(W e).1*U₁ (name i e)=ζ e*X (name i e)+η e

def display (σ:List V) (X Y U₁ U₂:V→K):Prop:=
  ∃M:Motor K,∀i∈σ,U₁ i=M.X (X i) (Y i) ∧ U₂ i=M.Y (X i) (Y i)

def inspect (k m:Nat) (f:ChartCoef K) (X:V→K) (W:Quad V→K×K)
    (ζ η:Quad V→K) (e:Quad V):Prop:=
  script m f [ζ e,η e,X (pick k .C e),X (pick k .B e),X (pick k .A e),(W e).1,(W e).2]=0

structure Sheet (E:List (Quad V)) (X Y U₁ U₂:V→K) (W:Quad V→K×K) (ζ η:Quad V→K)
    (Z:V→Fin 4→K) (C T:Quad V→Fin 4→K) : Prop where
  lines : stacked E X Z C T
  y : ∀p,Y p=Z p 0
  row : ∀e,C e 0=(W e).1
  off : ∀e,T e 0=(W e).2
  left : ∀p,U₁ p-X p*Z p 1=Z p 2
  right : ∀p,U₂ p-Y p*Z p 1=Z p 3
  push : ∀e∈E,C e 3-(W e).1*C e 2+(W e).2*C e 1=ζ e ∧
    T e 3-(W e).1*T e 2+(W e).2*T e 1=η e

theorem Sheet.project (h:Sheet E X Y U₁ U₂ W ζ η Z C T₄) (p:all_points σ X Y Z):
    display σ X Y U₁ U₂:=by
  obtain ⟨r,m,n,h₁⟩:=p 1
  obtain ⟨a,b,c,h₂⟩:=p 2
  obtain ⟨d,e,f,h₃⟩:=p 3
  refine ⟨⟨c,f,a+n,b,d,e+n,r,m⟩,?_⟩
  intro i hi
  have j:=h₁ i hi
  have u:=h₂ i hi
  have v:=h₃ i hi
  have t:=h.left i
  have k:=h.right i
  dsimp only [Motor.X,Motor.Y,Array101.Pearl.xfield,Array101.Pearl.yfield]
  grind only

theorem Sheet.read (h:Sheet E X Y U₁ U₂ W ζ η Z C T₄) (a:e₀∈E)
    (g:inspect k m f X W ζ η e₀):stain m f (audit k X C T₄ e₀)=0:=by
  change script m f [C e₀ 3-C e₀ 0*C e₀ 2+T₄ e₀ 0*C e₀ 1,
    T₄ e₀ 3-C e₀ 0*T₄ e₀ 2+T₄ e₀ 0*T₄ e₀ 1,X (pick k .C e₀),X (pick k .B e₀),
    X (pick k .A e₀),C e₀ 0,T₄ e₀ 0]=0
  rw [h.row,h.off,(h.push e₀ a).1,(h.push e₀ a).2]
  exact g

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem envelope {Z:V→Fin m→K} {C T:Quad V→Fin m→K} (r:Raw σ E X Y W R) (l:stacked E X Z C T) (e:Quad V) (he:e∈E):
    affineRows X σ Z 1 0 (C e) ∧ affineRows X σ Z 0 1 (T e):=by
  have x (f:(Fin m→K)→K) (lf:Linear f) (c d:K)
      (v:∀i∈σ,f (Z i)=c*X i+d):f (C e)=c ∧ f (T e)=d:=by
    apply dual_single r he
    intro o
    have a:=v _ (designate r.gr o e he)
    have t:Z (name o e)=(fun i=>T e i+X (name o e)*C e i):=by
      funext i
      have t₁:Z (name o e) i=C e i*X (name o e)+T e i:=l i e he o
      rw [t₁];grind
    rw [t,lf] at a
    grind
  constructor
  · intro f lf c d v
    rw [(x f lf c d v).1];grind
  intro f lf c d v
  rw [(x f lf c d v).2];grind


theorem fill (r:Raw σ E X Y W R) (g:phase E X U₁ U₂ W ζ η)
    (u:unrolled E X Y U₁ U₂):∃Z C T,Sheet E X Y U₁ U₂ W ζ η Z C T:=by
  obtain ⟨z,⟨a,b,h₁⟩,⟨c,d,h₂⟩,l,m,h₃⟩:=u
  refine ⟨fun i=>packet (Y i) (z i) (U₁ i-X i*z i) (U₂ i-Y i*z i),
    fun e=>packet (W e).1 (a e) (c e) (l e),
    fun e=>packet (W e).2 (b e) (d e) (m e),
    ?_,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,?_⟩
  · intro j e he o
    have v:j=0 ∨ j=1 ∨ j=2 ∨ j=3:=by omega
    rcases v with rfl|rfl|rfl|rfl
    · exact r.sh _ he _ (chosen o e)
    · exact h₁ e he o
    · exact h₂ e he o
    exact h₃ e he o
  intro e he
  change l e-(W e).1*c e+(W e).2*a e=ζ e ∧ m e-(W e).1*d e+(W e).2*b e=η e
  apply dual_single r he
  intro i
  have y:=r.sh _ he _ (chosen i e)
  have v:=g e he i
  have e₁:=h₁ e he i
  have e₂:=h₂ e he i
  have e₃:=h₃ e he i
  dsimp only at e₂ e₃
  grind only

end Mast

end
end Aperture101.Motion

import ApertureSaucer101
/- Positive-density prescribing both velocity components in a balanced motion forces a single projective display. -/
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
variable {f₁ f₂:ChartCoef K} {b':Bool} {A:Ultra} {D₀:Diff T}

def parts (k m:Nat) (X Y U₁ U₂:V→K) (f₁ f₂:ChartCoef K) (e:Quad V):Prop:=
  let p:=pick k .A e
  script m f₁ [U₁ p,X p,Y p]=0 ∧ script m f₂ [U₂ p,X p,Y p]=0

theorem Sheet.axis (h:Sheet E X Y U₁ U₂ W ζ η Z C T₄) (a:e₀∈E)
    (g:parts k m X Y U₁ U₂ f₁ f₂ e₀):
    test m f₁ true (audit k X C T₄ e₀)=0 ∧ test m f₂ false (audit k X C T₄ e₀)=0:=by
  let p:=pick k .A e₀
  have y:height (audit k X C T₄ e₀) 0=Y p:=by
    rw [h.y p]
    exact (h.lines 0 e₀ a (spinRole k .A)).symm
  have H (i:Fin 4):height (audit k X C T₄ e₀) i=Z p i:=
    (h.lines i e₀ a (spinRole k .A)).symm
  have t:=h.left p
  have s:=h.right p
  simp only [test,chosen_axis,if_true,if_false,Bool.false_eq_true,y,H]
  change script m f₁ [Z p 2+X p*Z p 1,X p,Y p]=0 ∧ script m f₂ [Z p 3+Y p*Z p 1,X p,Y p]=0
  rw [show Z p 2+X p*Z p 1=U₁ p by grind,show Z p 3+Y p*Z p 1=U₂ p by grind]
  exact g

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem fine_pair (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B) (k m:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ζ η:Quad V→K} {f₁ f₂:ChartCoef K},
      N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      phase E X U₁ U₂ W ζ η→unrolled E X Y U₁ U₂→Active m 3 f₁→Active m 3 f₂→
      σ.length^2≤B*count E (parts k m X Y U₁ U₂ f₁ f₂)→display σ X Y U₁ U₂:=by
  obtain ⟨N,_,p⟩:=blanket law cg bar cp rp jp bp k (0+m*4+m*4+m*4)
  refine ⟨N+B+2,by omega,?_⟩
  intro σ E X Y U₁ U₂ W ζ η f₁ f₂ n r j g u h₁ h₂ d
  obtain ⟨Z,C,T,a⟩:=fill r g u
  have large:2≤E.length:=by
    by_cases z:2≤E.length
    · exact z
    have c:count E (parts k m X Y U₁ U₂ f₁ f₂)≤E.length:=List.length_filter_le _ _
    have v:B*count E (parts k m X Y U₁ U₂ f₁ f₂)≤B*1:=Nat.mul_le_mul_left _ (by omega)
    have y:σ.length≤σ.length^2:=Nat.le_self_pow (by decide) _
    omega
  obtain ⟨e,he,l,hl,ne⟩:=Parallel.distinct j r large
  obtain ⟨u,v⟩:=envelope r a.lines e he
  have b:C e 0≠C l 0:=by rw [a.row,a.row];exact ne
  obtain ⟨ℓ,v₀,w⟩:=unit_axis u (envelope r a.lines l hl).1 b

  apply a.project
  apply Classical.byContradiction
  intro np
  obtain ⟨ρ,hρ,qρ,fρ⟩:=variation u v v₀ a.y w np
  by_cases hv:ρ 2≠0 ∨ ρ 1≠0
  · have d':σ.length^2≤B*count E (fun e=>test m f₁ true (audit k X C T e)=0):=
      Nat.le_trans d (Nat.mul_le_mul_left _ (count_mono E (fun _ x t=>(a.axis x t).1)))
    exact axis_probe u v v₀ w h₁ qρ hρ true hv (p (by omega) r j a.lines (tint_test m f₁ true) d')
  have d':σ.length^2≤B*count E (fun e=>test m f₂ false (audit k X C T e)=0):=
    Nat.le_trans d (Nat.mul_le_mul_left _ (count_mono E (fun _ x t=>(a.axis x t).2)))
  have hv':ρ 3≠0 ∨ ρ 1≠0:=by grind only
  exact axis_probe u v v₀ w h₂ qρ hρ false hv' (p (by omega) r j a.lines (tint_test m f₂ false) d')
end Mast

end
end Aperture101.Motion

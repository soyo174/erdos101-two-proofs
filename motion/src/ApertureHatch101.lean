import ApertureCapsule101
/- Denominator-cleared three-role equations for infinitesimal motions as bounded-degree polynomial probes. -/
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

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

variable {f₃ g₃:(ι→K)→K} {g₂:(ι→K)→(κ→K)→K}
    {ψ:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ':Type} {sk:(Fin m×Bool→K)→K} {Y₁ Y₂:Fin (m+1)→K}

variable {A₂:Trio→(ι→K)→K} {H₂:Trio→(Fin m×Bool→K)→K} {j₂:Trio} {c₂:Trio→K} {b₀:Role→K}

variable {f₄ g₄:ChartCoef K} {ℓ₀:List (Fin m×Bool)} {ℓ₂:List (ι⊕Role)}
  {v₀:Nat→(ι→K)→K}

variable {F₁:(Fin m→K)→K} {x₁ y₁:Fin m→K} {q₁:Nat}

variable {p₁:(Register (Fin m)→K)→K} {C₁ D₁:Quad V→Fin m→K}
  {Ξ:(Fin m→K)→Prop} {Z₁:V→Fin q₁→K} {ell₁ μ₁:Fin q₁→K}
  {Y₃:Fin (m+1)→K} {w₁:Fin q₁→(Fin (m+1)→K)→K}

variable {C₂ D₂:Quad V→Fin q₁→K} {p₂:(Register (Fin q₁)→K)→K}
    {U₂:Register (Fin m)→K} {e₂:Quad V}

open Sundial (Grad stays approaching)
variable {a₃ b₃:Fin q₁} {P₃ Q₃ R₃:(Fin q₁→K)→K} {O₃ P₄ Q₄:Fin q₁→K}
  {U₃ V₃ T₃:(Fin q₁→K)→(Fin q₁→K)→K}
  {L₀:List ((Fin q₁→K)→K)}

variable {F₃ G₃ H₃:(ι→K)→K} {O₄ X₄ Z₄:ι→K} {b₄:ι}
    {S₃ T₄:V→K}
open Array101.Harp (Scalar)

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tint.plug {v:(κ→K)→ι→K} (f:Tint n F₃) (z:∀i,Tint m (fun p=>v p i)):
    Tint (n*m) (fun p=>F₃ (v p)):=by
  obtain ⟨_,h⟩:=f
  induction h with
  | lit c=>exact .lit c
  | sub _ _ a b=>exact a.sub b
  | @ramp n i _ _ _ a=>rw [Nat.succ_mul,Nat.add_comm];exact (z i).mul a

def tangentTerm (P Q H:(ι→K)→K) (d:K) (u v w:ι→K) (b c:K):K:=
  (Q u-d*P u)*H v*H w*(b-c)

def compass (P Q H:(ι→K)→K) (d:K) (u v w:ι→K) (a b c:K):K:=
  tangentTerm P Q H d u v w b c+tangentTerm P Q H d v w u c a+
  tangentTerm P Q H d w u v a b

def quay (r:Register ι→K) (a:Option Bool) (j:ι):K:=
  r (.inl (j,true))*r (.inr a)+r (.inl (j,false))

def dialMotion (P Q H:(ι→K)→K) (b:ι) (r:Register ι→K):K:=
  compass P Q H (r (.inl (b,true))) (quay r none) (quay r (some false))
    (quay r (some true)) (r (.inr none)) (r (.inr (some false))) (r (.inr (some true)))

def gear (n:Nat):Nat:=1+n*2+n*2+n*2+1

theorem onRack (u v:ι→K) (x y z:K):
    dialMotion F₃ G₃ H₃ b₄ (rack3 u v x y z)=
    compass F₃ G₃ H₃ (u b₄) (stroke u v x) (stroke u v y) (stroke u v z) x y z:=rfl

theorem Tint.quay (i:ι) (b:Option Bool):
    Tint 2 (fun r:Register ι→K=>Motion.quay r b i):=
  ((Tint.coord (ι:=Register ι) (K:=K) (.inl (i,true))).mul (Tint.coord (ι:=Register ι) (K:=K) (.inr b))).sum
    ((Tint.coord (ι:=Register ι) (K:=K) (.inl (i,false))).raise (by decide))

theorem Tint.post (a:Tint n F₃) (b:Tint n G₃) (c:Tint n H₃)
    (i:ι) (u v w:Option Bool):
    Tint (gear n) (fun r:Register ι→K=>
      tangentTerm F₃ G₃ H₃ (r (.inl (i,true))) (Motion.quay r u) (Motion.quay r v)
       (Motion.quay r w) (r (.inr v)) (r (.inr w))):=by
  have t (f:(ι→K)→K) (p:Tint n f) (j:Option Bool):
      Tint (n*2) (fun r:Register ι→K=>f (Motion.quay r j)):=
    p.plug (v:=fun r=>Motion.quay r j) (fun q=>Tint.quay q j)
  have m:=((t _ b u).raise (show n*2≤1+n*2 by omega)).sub
    ((Tint.coord (ι:=Register ι) (K:=K) (.inl (i,true))).mul (t _ a u))
  exact ((m.mul (t _ c v)).mul (t _ c w)).mul
    ((Tint.coord (ι:=Register ι) (K:=K) (.inr v)).sub (Tint.coord (ι:=Register ι) (K:=K) (.inr w)))

theorem Tint.dial (a:Tint n F₃) (b:Tint n G₃) (c:Tint n H₃) (i:ι):
    Tint (gear n) (dialMotion F₃ G₃ H₃ i):=
  ((a.post b c i none (some false) (some true)).sum (a.post b c i (some false) (some true) none)).sum
    (a.post b c i (some true) none (some false))

def atlasVal (P H:(ι→K)→K) (u:ι→K):K:=P u*(H u)⁻¹

theorem compass_zero (p:F₃ O₄-d*G₃ O₄=H₃ O₄*(u*x+v)) (q:F₃ X₄-d*G₃ X₄=H₃ X₄*(u*y+v))
    (r:F₃ Z₄-d*G₃ Z₄=H₃ Z₄*(u*z+v)): compass G₃ F₃ H₃ d O₄ X₄ Z₄ x y z=0:=by
  unfold compass tangentTerm
  rw [p,q,r]
  grind

theorem canon_eq (r:H₃ O₄≠0) (a:atlasVal G₃ H₃ O₄-d*atlasVal F₃ H₃ O₄=u):
    G₃ O₄-d*F₃ O₄=H₃ O₄*u:=by
  unfold atlasVal at a
  have m:=Field.mul_inv_cancel r
  rw [←a]
  grind

end algebra

/-- Row-wise differential incidence, without the unneeded derivatives of the slope and intercept. -/
def swept (g U V:ι→K) (e:Quad ι) (s:K):Prop:=
  ∃a b:K,∀o:Role,V (name o e)-s*U (name o e)=a*g (name o e)+b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stacked.foot (st:stacked t g Z₁ C₂ D₂) (ep:e'∈t) (o:Role):
    stroke (C₂ e') (D₂ e') (g (name o e'))=Z₁ (name o e'):=by
  funext i
  exact (st i _ ep o).symm

theorem stacked.view (r:Raw s t g h w' R) (st:stacked t g Z₁ C₂ D₂) (ep:e'∈t)
    (y:∀i∈s,Z₁ i b₃=h i):C₂ e' b₃=(w' e').1∧D₂ e' b₃=(w' e').2:=by
  apply dual_single r ep
  intro o
  rw [←st b₃ _ ep o]
  dsimp only
  rw [y _ (designate r.gr o _ ep)]
  apply r.sh _ ep
  cases o <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]

theorem stacked.dial (r:Raw s t g h w' R) (st:stacked t g Z₁ C₂ D₂) (ep:e'∈t)
    (y:∀i∈s,Z₁ i b₃=h i) (n:∀i∈s,R₃ (Z₁ i)≠0)
    (l:swept g (fun p=>atlasVal P₃ R₃ (Z₁ p)) (fun p=>atlasVal Q₃ R₃ (Z₁ p)) e' (w' e').1):
    dialMotion P₃ Q₃ R₃ b₃ (audit 0 g C₂ D₂ e')=0:=by
  obtain ⟨a,b,v⟩:=l
  have j (o:Role):=canon_eq (d:=(w' e').1) (F₃:=P₃) (G₃:=Q₃)
     (n _ (designate r.gr o _ ep)) (v o)
  unfold audit
  rw [onRack,(st.view r ep y).1]
  change compass P₃ Q₃ R₃ (w' e').1 (stroke (C₂ e') (D₂ e') (g (name .A e')))
    (stroke (C₂ e') (D₂ e') (g (name .B e'))) (stroke (C₂ e') (D₂ e') (g (name .C e')))
    (g (name .A e')) (g (name .B e')) (g (name .C e'))=0
  rw [st.foot ep .A,st.foot ep .B,st.foot ep .C]
  exact compass_zero (j .A) (j .B) (j .C)

end
end Aperture101.Motion

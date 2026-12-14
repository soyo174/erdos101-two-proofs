import ApertureNotch101
/- Finite field-linear separation and interpolation on an affine span, independently of the choice of frame. -/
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

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Subplane (P:(Fin m→K)→Prop):Prop:=
  P (fun _=>0) ∧ ∀x y:Fin m→K,∀c:K,P x→P y→P (fun i=>x i+c*y i)

theorem crosscut (h:Subplane Ξ) (w:Fin m→K) (l:List (Fin m)):
    (∃v,Ξ v ∧ ∀i∈l,v i=w i) ∨
    (∃f:(Fin m→K)→K,Linear f ∧ (∀v,Ξ v→f v=0) ∧ f w≠0):=by
  induction l generalizing Ξ w with
  | nil=>exact .inl ⟨_,h.1,by simp⟩
  | cons i l ih=>
    by_cases u:∃v,Ξ v ∧ v i≠0
    · obtain ⟨v,p,a⟩:=u
      let f (b:Fin m→K):=b i*(v i)⁻¹
      have fi (b):f b*v i=b i:=by
        unfold f
        have:=Field.mul_inv_cancel a
        grind
      let E (b:Fin m→K):=Ξ b ∧ b i=0
      have sp:Subplane E:=by
        refine ⟨⟨h.1,rfl⟩,?_⟩
        rintro b c t ⟨b₁,b₂⟩ ⟨c₁,c₂⟩
        exact ⟨h.2 _ _ _ b₁ c₁,by grind⟩
      let cut (b:Fin m→K) (j:Fin m):=b j+(-f b)*v j
      have k (b:Fin m→K):Ξ b→E (cut b):=by
        intro g
        have:=fi b
        exact ⟨h.2 _ _ _ g p,by unfold cut;grind⟩
      rcases ih sp (cut w) with ⟨b,⟨g,z⟩,x⟩|⟨d,u,t,e⟩
      · left
        refine ⟨_,h.2 b v (f w) g p,?_⟩
        intro j m
        rcases List.mem_cons.mp m with rfl|o
        · have:=fi w;grind
        have:=x _ o
        unfold cut at this
        grind
      right
      refine ⟨fun b=>d b-f b*d v,?_,?_,?_⟩
      · intro b c r
        dsimp only
        rw [u]
        unfold f
        grind
      · intro b g
        have y:=t _ (k b g)
        unfold cut at y
        rw [u] at y
        grind
      unfold cut at e
      rw [u] at e
      grind
    by_cases p:w i=0
    · rcases ih h w with ⟨b,g,z⟩|d
      · left
        refine ⟨b,g,?_⟩
        intro j m
        rcases List.mem_cons.mp m with rfl|v
        · have: b j=0:=Classical.byContradiction fun n=>u ⟨b,g,n⟩
          grind
        exact z j v
      exact .inr d
    exact .inr ⟨fun b=>b i,fun _ _ _=>rfl,
      fun b g=>Classical.byContradiction fun n=>u ⟨b,g,n⟩,p⟩

theorem Subplane.fill (h:Subplane Ξ) (w:Fin m→K)
    (p:∀f:(Fin m→K)→K,Linear f→(∀v,Ξ v→f v=0)→f w=0):Ξ w:=by
  rcases crosscut h w (List.finRange m) with ⟨b,g,t⟩|⟨f,a,j,z⟩
  · rwa [←show b=w by funext i;exact t _ (List.mem_finRange i)]
  exact (z (p f a j)).elim

def layout (C:Fin q₁→(Fin (m+1)→K)→K) (v:Fin (m+1)→K) (i:Fin q₁):=C i v

def affineRows (x:V→K) (s:List V) (Z:V→Fin q₁→K) (a b:K) (u:Fin q₁→K):Prop:=
  ∀f:(Fin q₁→K)→K,Linear f→∀c d:K,(∀i∈s,f (Z i)=c*x i+d)→f u=c*a+d*b

def firmRows (x:V→K) (s:List V) (Z:V→Fin q₁→K):Prop:=
  ∀f:(Fin q₁→K)→K,Linear f→∀c d:K,(∀i∈s,f (Z i)=c*x i+d)→
    c=0 ∧ d=0 ∧ ∀a,f a=0

theorem firmRows.all {b:Fin q₁→K} {c d:K} (h:firmRows g s Z₁):affineRows g s Z₁ c d b:=by
  intro f a x y u
  obtain ⟨rfl,rfl,q⟩:=h _ a x y u
  rw [q]
  grind

theorem throughout (u:∀j,Linear (w₁ j)):
    Subplane (fun y=>∃q:Fin (m+1)→K,q 0=0 ∧ layout w₁ q=y):=by
  refine ⟨⟨fun _=>0,rfl,?_⟩,?_⟩
  · funext i
    exact (u i).zero
  rintro _ _ c ⟨p,b,rfl⟩ ⟨q,o,rfl⟩
  refine ⟨fun i=>p i+c*q i,by grind,?_⟩
  funext i
  exact u _ _ _ _
end algebra

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem realize_row (u:∀j,Linear (w₁ j)) (head:∀i,Y₀ i 0=g i)
    (fit:∀i∈s,∀j,Z₁ i j=μ₁ j+w₁ j (Y₀ i)) (p:affineRows g s Z₁ a b ell₁):
    ∃q:Fin (m+1)→K,q 0=a ∧ ∀j,w₁ j q+b*μ₁ j=ell₁ j:=by
  let v:Fin (m+1)→K:=fun _=>1
  let R:Fin q₁→K:=fun i=>ell₁ i+(-a)*layout w₁ v i+(-b)*μ₁ i
  have move:∃q:Fin (m+1)→K,q 0=0 ∧ layout w₁ q=R:=by
    apply Subplane.fill (throughout u) R
    intro f lin kill
    have on (y:Fin (m+1)→K):f (layout w₁ y)=y 0*f (layout w₁ v):=by
      have r:=kill (layout w₁ (fun i=>y i+(-(y 0))*v i)) ⟨_,by unfold v;grind,rfl⟩
      rw [show layout w₁ (fun i=>y i+(-(y 0))*v i)=
          (fun j=>layout w₁ y j+(-(y 0))*layout w₁ v j) by funext j;exact u j _ _ _,lin] at r
      grind
    have fixed:f ell₁=f (layout w₁ v)*a+f μ₁*b:=by
      apply p _ lin
      intro i h
      have t:Z₁ i=(fun j=>μ₁ j+1*layout w₁ (Y₀ i) j):=by
        funext j
        rw [fit i h j,Semiring.one_mul]
        rfl
      rw [t,lin,on,head]
      grind
    unfold R
    rw [lin (fun i=>ell₁ i+(-a)*layout w₁ v i) μ₁ (-b),lin]
    grind
  obtain ⟨q,e,z⟩:=move
  refine ⟨fun i=>q i+a*v i,by unfold v;grind,?_⟩
  intro i
  have y:=congrFun z i
  unfold R layout at y
  rw [u i]
  grind

end algebra

end
end Aperture101.Motion

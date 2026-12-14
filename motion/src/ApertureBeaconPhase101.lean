import ApertureBeaconDye101
/- Rational ray recognition from two sparse zero sets; no determinant or higher-order escape needed. -/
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

variable {G₀:(V→K)→Prop} {J₀:V→V→K} {s₀:List V} {Z₀:V→K} {π:Trace.Map S}

theorem Image.key (h:Image s t X l Z u L) : Key (Scalar t X) s u:=by
  intro f w k p m
  have n:∀q∈u,Z q*f q=0:=fun q i=>by rw [k _ i];grind only
  have e:∀r:List V,r⊆u→value r L (fun q=>Z q*f q) p=0:=by
    intro r
    induction r with
    | nil=>intro;rfl
    | cons q r ih=>
      intro b
      rw [value_cons,n _ (b List.mem_cons_self),ih (fun _ i=>b (List.mem_cons_of_mem _ i))]
      grind only
  have a:=(h.iff f).mp w p m
  rw [e _ (List.Subset.refl _)] at a
  have z:=h.nonzero p
  grind

theorem Sheet.delta (a:Sheet s t X Z D l n) (r:Image s t X l Z u L)
    (b:Base S) (d:Repro D G₀ S s₀) (g:∀f,G₀ f→D f)
    (e:s⊆s₀) (v:∀p∈u,Ray S G₀ p (h p)) (m:q∈u) :
    ∃f,G₀ f ∧ ∀p∈s, f p=(Z q*(h q)⁻¹)*((Z p)⁻¹*L q p):=by
  obtain ⟨f,j,k⟩:=a.extend (r.columns q m)
  have z:=(v _ m).1
  have nz:=a.nonzero q
  obtain ⟨π,t₀,y⟩:=Trace.project b (show h q*(Z q)⁻¹≠0 by grind)
  obtain ⟨f₀,j₀,k₀⟩:=d f j π t₀
  have J:=a.restrict (g _ j₀)
  have c:∀p∈u,f₀ p=(Z q*(h q)⁻¹)*f p:=by
    intro p i
    have x:=k₀ _ (e (r.sub i)) _ (v _ i)
    rw [k _ (r.sub i),r.eye _ m _ i] at x ⊢
    have r:=(v _ i).1
    by_cases y₀:p=q
    · subst p
      simp only [atom,if_true,Semiring.mul_one,y] at x ⊢
      grind
    simp only [atom,if_neg y₀,Semiring.mul_zero,π.zero] at x ⊢
    grind
  have v₀:=(Array101.Harp.scalar t X).erase J (a.restrict j) (Z q*(h q)⁻¹)
  have y₀:=r.key _ v₀ (fun p i=>by rw [c _ i];grind only)
  refine ⟨f₀,j₀,?_⟩
  intro p i
  have h₀:=y₀ _ i
  rw [←k _ i]
  grind only

def phase (Z h:V→K) (p q:V):K:=(h p*(Z p)⁻¹)*(Z q*(h q)⁻¹)

theorem Sheet.share (a:Sheet s t X Z D l n) (r:Image s t X l Z u L)
    (b:Base S) (w:∀x∈l,S x) (d:Repro D G₀ S s₀) (g:∀f,G₀ f→D f)
    (e:s⊆s₀) (v:∀i∈u,Ray S G₀ i (h i)) (m:q∈u)
    (i:p∈s) (p₀:Ray S G₀ p (h p)) (o:L q p≠0) :
    S (phase Z h p q):=by
  obtain ⟨f,j,k⟩:=a.delta r b d g e v m
  have z:=b.mul (p₀.2 _ j) (b.inv (w _ (r.price _ m _ i)) o)
  rw [k _ i] at z
  have d₀:=Field.mul_inv_cancel o
  apply Eq.mp _ z
  apply congrArg S
  unfold phase
  grind only


theorem phase_triangle (b:Base S) (n:∀i,Z i≠0) (k:∀i,h i≠0)
    (f:S (phase Z h p q)) (g:S (phase Z h p r₀)) :
    S (phase Z h q r₀):=by
  have z:=n p
  have r:=n q
  have v:=k p
  have w:=k q
  have a:phase Z h p q≠0:=by unfold phase;grind
  have e:phase Z h q r₀=(phase Z h p q)⁻¹*phase Z h p r₀:=by
    have j:=Field.mul_inv_cancel a
    have c:phase Z h p q*phase Z h q r₀=phase Z h p r₀:=by
      unfold phase
      have e₀:=Field.mul_inv_cancel r
      have e₁:=Field.mul_inv_cancel w
      grind only
    rw [←c,←Semiring.mul_assoc,Field.inv_mul_cancel a,Semiring.one_mul]
  rw [e]
  exact b.mul (b.inv f a) g

theorem phase_all (r:Image s t X l Z u L)
    (b:Base S) (w:∀x∈l,S x) (g:∀f,G₀ f→Scalar t X f)
    (n:∀i,h i≠0) (v:∀i∈u,Ray S G₀ i (h i))
    (c:∀q∈u,S (phase Z h p q)) : ∀i∈s,Color S G₀ i:=by
  let d:=h p*(Z p)⁻¹
  have nz:d≠0:=by
    have :=r.nonzero p
    have :=n p
    unfold d;grind
  intro i m
  refine ⟨d*Z i,by have :=r.nonzero i;grind,?_⟩
  intro f j
  have e:∀q∈u,S (d*Z q*f q):=by
    intro q k
    have a:=b.mul (c _ k) ((v _ k).2 f j)
    apply Eq.mp _ a
    apply congrArg S
    have y:=Field.inv_mul_cancel (n q)
    unfold phase d
    grind only
  have y:=value_tint (p:=i) (x:=1) (L:=L) b
    (fun q k=>by rw [Semiring.one_mul];exact w _ (r.price _ k _ m)) e
  rw [Semiring.one_mul] at y
  have r₀:∀P:List V,value P L (fun q=>d*Z q*f q) i=d*value P L (fun q=>Z q*f q) i:=by
    intro P
    induction P with
    | nil=>change (0:K)=d*0;grind only
    | cons q P ih=>rw [value_cons,value_cons,ih];grind only
  rw [r₀,(r.iff f).mp (g _ j) _ m,←Semiring.mul_assoc] at y
  exact y
end Beacon
end
end Aperture101.Motion

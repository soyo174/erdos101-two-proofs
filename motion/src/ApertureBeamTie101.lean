import ApertureBeamCash101
/- The local chart can be moved into the first field by a correction from a fixed finite list. -/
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
variable {A₁:V→V→K} {P₀:(V→K)→Prop}

theorem band_three (h:x∈l) (g:y∈l) (k:z∈l):x*(y*z)⁻¹∈band l 3:=
  band_mixed (band_under (band_under (n:=0) h)) (band_inv (band_mixed (n:=0) g k))

theorem phase_nonzero (n:∀p,Z p≠0) (k:∀p,h p≠0) (p q:V):phase Z h p q≠0:=by
  have a:=n p
  have b:=n q
  have c:=k p
  have d:=k q
  unfold phase
  grind

theorem from_pair (b:Base S) (n:∀p,Z p≠0) (k:∀p,h p≠0)
    {o₀:V} (d:y≠0) (e:z≠0)
    (m:S (phase Z h r₀ q*x)) (j:S (phase Z h p q*y)) (w:S (phase Z h r₀ o₀*z)):
    S ((x*(y*z)⁻¹)*phase Z h o₀ p):=by
  have eq₀:phase Z h o₀ p*phase Z h p q*phase Z h r₀ o₀=phase Z h r₀ q:=by
    have i:=Field.inv_mul_cancel (n o₀)
    have f:=Field.inv_mul_cancel (k o₀)
    have g:=Field.inv_mul_cancel (n p)
    have t:=Field.inv_mul_cancel (k p)
    unfold phase
    grind only
  have eq₁:phase Z h r₀ q*x =
      ((x*(y*z)⁻¹)*phase Z h o₀ p)*((phase Z h p q*y)*(phase Z h r₀ o₀*z)):=by
    have i:=Field.inv_mul_cancel (show y*z≠0 by grind)
    rw [←eq₀]
    grind only
  have j₀:=phase_nonzero n k p q
  have j₁:=phase_nonzero n k r₀ o₀
  have r:(phase Z h p q*y)*(phase Z h r₀ o₀*z)≠0:=by grind
  have q₀:=b.mul m (b.inv (b.mul j w) r)
  rwa [eq₁,Semiring.mul_assoc _ ((phase Z h p q*y)*(phase Z h r₀ o₀*z)),Field.mul_inv_cancel r,
    Semiring.mul_one] at q₀

theorem Cash.tie (a:Cash t X h S) (b:Base S) (r:Image s t X l Z u L)
    (k:FullKeys s t X 2) (nd:s.Nodup) (g:s≠[]) :
    ∃o:V,∃d:V→K,(∀p,d p≠0) ∧ ∀p∈s,d p∈band l 3 ∧ S (d p*phase Z h o p):=by
  obtain ⟨j,m⟩:=s.exists_mem_of_ne_nil g
  obtain ⟨o,p₀,_⟩:=r.awake m
  have sz:s.length<2*s.length:=by have :=List.length_pos_iff.mpr g;omega
  have e:∀p:V,∃d:K,d≠0 ∧ (p∈s→d∈band l 3 ∧ S (d*phase Z h o p)):=by
    intro p
    by_cases v:p∈s
    · obtain ⟨q,y,f⟩:=r.awake v
      obtain ⟨i,j,z,w⟩:=r.intersect k (List.Subset.refl _) nd sz y p₀
      refine ⟨L q i*(L q p*L o i)⁻¹,by grind,fun _=>⟨?_,?_⟩⟩
      · exact band_three (r.price _ y _ j) (r.price _ y _ v) (r.price _ p₀ _ j)
      exact from_pair b r.nonzero a.tagged.1 f w
        (a.column b r y j) (a.column b r y v) (a.column b r p₀ j)
    exact ⟨1,by grind,fun u=>False.elim (v u)⟩
  obtain ⟨d,t⟩:=Classical.axiomOfChoice e
  exact ⟨o,d,fun p=>(t p).1,fun p=>(t p).2⟩


theorem charge_twist (n:∀p,Z p≠0) (m:∀p,f p≠0) (e:∀p,h p=Z p*f p)
    (p q r:V) (X:V→K) : charge X h p q r=charge X Z p q r*(f p*(f q)⁻¹):=by
  have j:=n q
  have k:=m q
  have y:(Z q*f q)⁻¹=(Z q)⁻¹*(f q)⁻¹:=by grind
  unfold charge
  rw [e p,e q,y]
  grind only

theorem charge_common (n:∀p,Z p≠0) (m:∀p,f p≠0) (c:K) (u:c≠0)
    (e:∀p,h p=Z p*(c*f p)) (p q r:V) (X:V→K) :
    charge X h p q r=charge X Z p q r*(f p*(f q)⁻¹):=by
  rw [charge_twist n (fun i=>show c*f i≠0 by have :=m i;grind) e]
  have j:=m q
  have y:(c*f q)⁻¹=c⁻¹*(f q)⁻¹:=by grind
  rw [y]
  have :=Field.mul_inv_cancel u
  grind only

theorem Cash.refresh (a:Cash t X h S) (b:Base S) (r:Image s t X l Z u L)
    (k:FullKeys s t X 2) (nd:s.Nodup) (g:s≠[]) (v:Seen s t)
    (z:Tagged t X Z (fun i=>i∈l)) :
    ∃f:V→K,(∀p,f p≠0) ∧ (∀p∈s,S (f p)) ∧
      Tagged t X (fun p=>h p*f p) (fun x=>x∈band l 6 ∧ S x):=by
  obtain ⟨o,d,m,w⟩:=a.tie b r k nd g
  let f:=fun p=>d p*phase Z h o p
  have n:∀p,f p≠0:=by
    intro p
    have :=m p
    have :=phase_nonzero r.nonzero a.tagged.1 o p
    unfold f;grind
  have cost:∀p∈s,S (f p):=fun p i=>(w p i).2
  let c:=h o*(Z o)⁻¹
  have nc:c≠0:=by
    have :=a.tagged.1 o
    have :=r.nonzero o
    unfold c;grind
  have e:∀p,h p*f p=Z p*(c*d p):=by
    intro p
    have :=Field.mul_inv_cancel (a.tagged.1 p)
    unfold f phase c;grind only
  refine ⟨f,n,cost,fun p=>by have :=n p;have :=a.tagged.1 p;grind,?_⟩
  intro g j i k y
  constructor
  · rw [charge_common r.nonzero m c nc e]
    exact band_mixed (band_wide _ 5 (z.2 g j i k y))
      (band_mixed (band_under (w _ (v _ j i)).1) (band_inv (w _ (v _ j k)).1))
  rw [charge_twist a.tagged.1 n (fun _=>rfl)]
  exact b.mul (a.tagged.2 g j i k y)
    (b.mul (cost _ (v _ j i)) (b.inv (cost _ (v _ j k)) (n _)))
end Beacon
end
end Aperture101.Motion

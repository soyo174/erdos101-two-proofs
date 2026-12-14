import ApertureBeaconBalance101
/- All finite closed products, allowing reverse arcs, are units at every good place. -/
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


def Marked (y:Tree table E) (e:Quad V):Prop:=
  ∃i,e∈table.rows (y.host i)

inductive Trail (R:Quad V→Prop) (X:V→K):V→V→K→Prop where
  | stay (p:V):Trail R X p p 1
  | arc (e:Quad V) (used:R e) (i j k:Role)
      (n:Ratio X (name i e) (name j e) (name k e)≠0):
      Trail R X (name i e) (name j e) (Ratio X (name i e) (name j e) (name k e))
  | turn {p q:V} {r:K}:Trail R X p q r→Trail R X q p r⁻¹
  | join {p q h:V} {r s:K}:Trail R X p q r→Trail R X q h s→Trail R X p h (r*s)

def toll (w:V→K) (p q:V) (r:K):K:=r*(w p*(w q)⁻¹)

theorem toll_swap {w:V→K} (n:∀p,w p≠0) (r:K) (p q:V) :
    toll w q p r⁻¹=(toll w p q r)⁻¹:=by
  unfold toll
  have i:=n p
  have j:=n q
  by_cases b:r=0 <;> grind

theorem toll_join {w:V→K} (n:∀p,w p≠0) (r s:K) (p q h:V) :
    toll w p h (r*s)=toll w p q r*toll w q h s:=by
  unfold toll
  have i:=Field.mul_inv_cancel (n q)
  grind only

theorem toll_change (n:∀p,Z p≠0) {w:V→K} (nz:∀p,w p≠0)
    (p q:V) (c d e r:K) (u:c≠0) (z:e≠0)
    (a:w p=Z p*c⁻¹*d) (b:w q=Z q*c⁻¹*e) :
    toll w p q r=toll Z p q r*d*e⁻¹:=by
  unfold toll
  have j:=n q
  have i:=nz q
  grind

theorem trails {R:Quad V→Prop} (v:Place O) (n:∀p,Z p≠0)
    (h:∀e,R e→∀i j k,Ratio X (name i e) (name j e) (name k e)≠0→
      Native O (charge X Z (name i e) (name j e) (name k e)))
    (b:Trail R X p q x):Native O (toll Z p q x):=by
  induction b with
  | stay p=>
    rw [toll,Field.mul_inv_cancel (n p),Semiring.mul_one]
    exact v.one_native
  | arc e m i j k u=>exact h e m i j k u
  | turn b ih=>
    rw [toll_swap n]
    exact ih.flip
  | join a b i j=>
    rw [toll_join n]
    exact i.mul v j

theorem Family.unit (a:Family table X A₀ D l) (y:Tree table E) (v:Place O) (h:Good O l)
    (b:Trail (Marked y) X p p x):Native O x:=by
  obtain ⟨w,c,r,n,z⟩:=a.align y v h
  suffices Native O (toll w p p x) by
    rwa [toll,Field.mul_inv_cancel (n p),Semiring.mul_one] at this
  refine trails v n ?_ b
  rintro e ⟨i,g⟩ j k o d
  obtain ⟨u,b₀,t₀⟩:=z i _ (a.cover _ e g j)
  obtain ⟨t,b₁,t₁⟩:=z i _ (a.cover _ e g k)
  let R:=Ratio X (name j e) (name k e) (name o e)
  have w₀:=(a.sheet (y.host i)).nonzero
  have nn:toll (A₀ (y.host i)) (name j e) (name k e) R≠0:=by
    have k₀:=w₀ (name j e)
    have k₁:=w₀ (name k e)
    unfold toll R;grind
  have m:=h _ ((a.tagged _).2 e g j k o)
  have d₀:Native O (toll (A₀ (y.host i)) (name j e) (name k e) R):=⟨nn,m.1,m.2 nn⟩
  change Native O (toll w (name j e) (name k e) R)
  rw [toll_change w₀ n _ _ _ _ _ _ (r i) b₁.1 t₀ t₁]
  exact (d₀.mul v b₀).mul v b₁.flip

end Beacon
end
end Aperture101.Motion

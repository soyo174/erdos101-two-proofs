import ApertureBeaconTest101
/- An exposed weighted coordinate at each label. All scales are actual field elements. -/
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


theorem value_vanish (h:∀q∈u,L q p=0) (f:V→K) : value u L f p=0:=by
  induction u with
  | nil=>rfl
  | cons a u ih=>
    rw [value_cons,h _ List.mem_cons_self,ih (fun q m=>h _ (List.mem_cons_of_mem _ m))]
    grind only

theorem Image.awake (r:Image s t X l Z u L) (m:p∈s) : ∃q∈u,L q p≠0:=by
  apply Classical.byContradiction
  intro h
  have k:∀q∈u,L q p=0:=fun q i=>Classical.byContradiction fun w=>h ⟨_,i,w⟩
  have j:=(r.iff _).mp (scalar_one t X) p m
  rw [value_vanish k] at j
  exact r.nonzero p (by grind only)

theorem Sheet.attain (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (m:p∈s) (x:K) : ∃f,D f ∧ Z p*f p=x ∧ ∀i∈s,Cheaper O (Z i*f i) x:=by
  obtain ⟨u,L,_,r⟩:=a.fit s (List.Subset.refl _) (fun _ _ i=>i)
  obtain ⟨q,j,o⟩:=r.awake m
  obtain ⟨f,d₀,eq⟩:=a.extend ((Array101.Harp.scalar t X).mul (r.columns q j)
    (x*(L q p)⁻¹))
  have b:∀i∈s,Z i*f i=x*((L q p)⁻¹*L q i):=by
    intro i n
    rw [eq _ n]
    have e:=Field.mul_inv_cancel (a.nonzero i)
    grind only
  refine ⟨_,d₀,?_,fun i n=>⟨_,v.mul ((h _ (r.price _ j _ m)).2 o)
    (h _ (r.price _ j _ n)).1,b _ n⟩⟩
  rw [b _ m,Field.inv_mul_cancel o,Semiring.mul_one]

structure Limit (O:K→Prop) (s:List V) (Z:V→K) (x:K) : Prop where
  nz:x≠0
  low:∀p∈s,Cheaper O (Z p) x
  met:∃p∈s,Z p=x

theorem some_limit (v:Place O) (n:∀p,Z p≠0) (b:s≠[]) : ∃x,Limit O s Z x:=by
  obtain ⟨q,m,h⟩:=v.peak Z b
  exact ⟨_,n q,h,_,m,rfl⟩

theorem Sheet.compare (a:Sheet s t X Z D l n) (v:Place O) (h:Good O l)
    (eq:∀f,D f→say O s Z f=say O s₁ Z₁ f)
    (b:Limit O s Z x) (c:Limit O s₁ Z₁ y) (m:p∈s) (r:p∈s₁) :
    Cheaper O (Z₁ p*y⁻¹) (Z p*x⁻¹):=by
  obtain ⟨f,d,k,j⟩:=a.attain v h m x
  have inside:Inside O s Z f:=by
    obtain ⟨q,e,z⟩:=b.met
    exact fun i n=>⟨_,e,z.symm ▸ j i n⟩
  have up:Inside O s₁ Z₁ f:=by
    exact of_decide_eq_true ((eq f d).symm.trans (decide_eq_true inside))
  obtain ⟨q,w,z⟩:=up p r
  obtain ⟨a₀,b₀,c₀⟩:=z.trans v (c.low _ w)
  refine ⟨_,b₀,?_⟩
  have j₀:=Field.mul_inv_cancel b.nz
  have j₁:=Field.mul_inv_cancel c.nz
  have f₀:f p≠0:=by intro z; exact b.nz (by rw [←k,z]; grind only)
  grind


end Beacon
end
end Aperture101.Motion

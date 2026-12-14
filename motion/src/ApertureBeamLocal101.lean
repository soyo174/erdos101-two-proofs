import ApertureBeamCharges101
/- The log cost of every global price on a retained row, simultaneously at a finite list of places. -/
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

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)
open Aperture101.Burst.Meter (Boards)
open Array101.Palette.Scale (zeta stars)


open Net (rad)
variable {c₀:K}

variable {v₁:Dial S} {g₁:List (Dial S)} 

variable {b:K}

theorem Dial.balance (a:Base S) (h:S x) (i:S y) (j:S z)
    (n:x≠0) (m:y≠0) (k:z≠0) (bill:rad (v₁.read (x*(y*z⁻¹)))≤w)
    (q:rad (v₁.read y-v₁.read z)≤b):rad (v₁.read x)≤w+b:=by
  rw [v₁.mult h (a.mul i (a.inv j k)) n (nonvanish m k),
    v₁.mult i (a.inv j k) m (by grind),v₁.invert a j k] at bill
  unfold rad at *
  grind

theorem Dial.offset (h:S x) (i:S y) (j:S z) (k:S w)
    (n:x≠0) (m:y≠0) (j₀:z≠0) (k₀:w≠0)
    (d:rad (v₁.read (x*z)-v₁.read (y*w))≤a)
    (l₁:rad (v₁.read z)≤b) (l₂:rad (v₁.read w)≤b):rad (v₁.read x-v₁.read y)≤a+2*b:=by
  rw [v₁.mult h j n j₀,v₁.mult i k m k₀] at d
  unfold rad at *
  grind

def quietPrice (X Z:V→K) (g₁:List (Dial S)) (h:K) (e:Quad V) :Prop:=
  ∀i j k:Role,charge X Z (name i e) (name j e) (name k e)≠0→
    ∀v∈g₁,rad (v.read (charge X Z (name i e) (name j e) (name k e)))≤h

theorem Renewed.control (a:Base S) (g₀:∀q∈l,S q)
    (w:Renewed s t X Z S l n) (p:Cash t X Z S) (sz:s.length≤m)
    (r:∀v∈g₁,Dial.Prices v l x) (see:Hull.Seen s t) (j:Scalar t X f)
    (h:∀i∈s,S (Z i*f i)) (nz:∀i∈s,Z i*f i≠0)
    (c:∀i∈s,∀v∈g₁,rad (v.read (Z i*f i))≤y) :
    ∃F:List V,F⊆s ∧ n*F.length≤g₁.length*s.length ∧
      ∀e∈t,(∀i:Role,name i e∉F)→quietPrice X Z g₁ (x+(roomFee m x+2*y)) e:=by
  obtain ⟨g,ng,sg,tg,sh⟩:=w
  let q:=fun i=>Z i*g i
  have hx:∀i∈s,q i*f i=g i*(Z i*f i):=fun _ _=>by unfold q;grind
  have k:∀i∈s,S (q i*f i):=fun i d=>by rw [hx _ d];exact a.mul (sg _ d) (h _ d)
  have u:∀i∈s,q i*f i≠0:=by
    intro i d;rw [hx _ d];have :=ng i;have :=nz _ d;grind
  let F:=missed g₁ s (fun i=>q i*f i) (roomFee m x)
  have sub:F⊆s:=by
    intro i b
    obtain ⟨_,_,r⟩:=List.mem_flatMap.mp b
    exact (List.mem_filter.mp r).1
  refine ⟨F,sub,missed.short a g₀ sh sz j k u r,?_⟩
  intro e d fine i b z n₀ v w
  have m₁:=see _ d i
  have m₂:=see _ d b
  have no:=missed.near (f:=fun i=>q i*f i) (x:=roomFee m x)
     m₁ m₂ (fine i) (fine b) w
  rw [hx _ m₁,hx _ m₂] at no
  have ob:=Dial.offset (sg _ m₁) (sg _ m₂) (h _ m₁) (h _ m₂)
    (ng _) (ng _) (nz _ m₁) (nz _ m₂) no (c _ m₁ _ w) (c _ m₂ _ w)
  apply Dial.balance a (p.tagged.2 _ d i b z) (sg _ m₁) (sg _ m₂) n₀ (ng _) (ng _) _ ob
  have lb:=tg.2 e d i b z
  rw [charge_twist p.tagged.1 ng (fun _=>rfl)] at lb
  exact (r _ w).2 _ lb (by have :=nonvanish (ng (name i e)) (ng (name b e));grind)

end Beacon
end
end Aperture101.Motion

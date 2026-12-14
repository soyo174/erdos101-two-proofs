import ApertureBeaconPerch101
/- A single path-potential for all finite places and the generated subfield; no class-number statement is needed. -/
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

variable {R':Quad V→Prop}

theorem Trail.nz (b:Trail R' X p q x):x≠0:=by
  induction b with
  | stay=>grind
  | arc _ _ _ _ _ n=>exact n
  | turn _ i=>grind
  | join _ _ i j=>grind

def Reach (R:Quad V→Prop) (X:V→K) (p q:V):Prop:=∃x,Trail R X p q x

theorem basepoint (R:Quad V→Prop) (X:V→K) (p:V):∃q,Reach R X q p:=
  ⟨p,1,Trail.stay _⟩

def treeRoot (R:Quad V→Prop) (X:V→K) (p:V):V:=Classical.choose (basepoint R X p)

def pathscale (R:Quad V→Prop) (X:V→K) (p:V):K:=
  Classical.choose (Classical.choose_spec (basepoint R X p))

theorem path_to (R:Quad V→Prop) (X:V→K) (p:V):
    Trail R X (treeRoot R X p) p (pathscale R X p):=
  Classical.choose_spec (Classical.choose_spec (basepoint R X p))

theorem choose_same {P Q:V→Prop} {m:∃x,P x} {n:∃x,Q x} (h:∀v,P v↔Q v):
    Classical.choose m=Classical.choose n:=by
  have e:P=Q:=funext fun v=>propext (h v)
  subst Q;rfl

theorem Trail.sync (r:Trail R' X p q x):treeRoot R' X p=treeRoot R' X q:=by
  apply choose_same
  intro v
  exact ⟨fun ⟨_,j⟩=>⟨_,j.join r⟩,fun ⟨_,j⟩=>⟨_,j.join r.turn⟩⟩

theorem Trail.close (r:Trail R' X p q x) :
    Trail R' X (treeRoot R' X p) (treeRoot R' X p) (toll (pathscale R' X) p q x):=by
  have u:=(path_to R' X q).turn
  rw [←r.sync] at u
  have h:=((path_to R' X p).join r).join u
  rwa [toll,←Semiring.mul_assoc,CommSemiring.mul_comm x]

def LocalUnit (l:List K) (x:K):Prop:=
  Gen (Ground K) l x ∧ x≠0 ∧ ∀O:K→Prop,Place O→Good O l→Native O x

def Regulated (R:Quad V→Prop) (X:V→K) (l:List K):Prop:=
  ∀p x,Trail R X p p x→LocalUnit l x

theorem Regulated.scaled (a:Regulated R' X l):
    (∀p,pathscale R' X p≠0) ∧ ∀e,R' e→∀i j k,
      Ratio X (name i e) (name j e) (name k e)≠0→
      LocalUnit l (charge X (pathscale R' X) (name i e) (name j e) (name k e)):=
  ⟨fun _=>(path_to ..).nz,fun e m i j k n=>a _ _ (Trail.arc e m i j k n).close⟩

theorem Family.regulate (a:Family table X A₀ D l) (k:Perch table s₀ X D)
    (y:Tree table E) :Regulated (Marked y) X l:=by
  intro p x r
  refine ⟨?_,r.nz,fun _ v h=>a.unit y v h r⟩
  intro S b _ j
  exact a.field k y b j r

theorem Trail.enlarge {R₀:Quad V→Prop} (v:Trail R' X p q x)
    (a:∀e,R' e→R₀ e):Trail R₀ X p q x:=by
  induction v with
  | stay=>exact Trail.stay _
  | arc e w i j k n=>exact Trail.arc e (a _ w) i j k n
  | turn h ih=>exact ih.turn
  | join r s i j=>exact i.join j

theorem Regulated.restrict {R₀:Quad V→Prop} (r:Regulated R' X l)
    (a:∀e,R₀ e→R' e) : Regulated R₀ X l:=fun _ _ u=>r _ _ (u.enlarge a)

end Beacon
end
end Aperture101.Motion

import ApertureBeamWitness101
/- Discrete unit boxes, and a sum-of-absolute-logs measure on the generated field. -/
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

abbrev Home (l:List K):K→Prop:=Gen (Ground K) l
abbrev KeysOf (l:List K):=List (Dial (Home l))
variable {J J₁ J₂:KeysOf l} {v₁:Dial (Home l)}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem basisHome (l:List K):Base (Home l):=Gen.base _ _

theorem LocalUnit.id (l:List K):LocalUnit l 1:=by
  refine ⟨(basisHome l).one,by grind,fun _ m _=>⟨by grind,m.one,?_⟩⟩
  rw [show (1:K)⁻¹=1 by grind]
  exact m.one

theorem LocalUnit.inv (a:LocalUnit l x):LocalUnit l (x⁻¹):=by
  have j:x⁻¹≠0:=by have :=a.2.1;grind
  refine ⟨(basisHome l).inv a.1 a.2.1,j,?_⟩
  intro O v h
  have m:=a.2.2 O v h
  exact ⟨j,m.2.2,by rw [Field.inv_inv];exact m.2.1⟩

theorem LocalUnit.mul (a:LocalUnit l x) (b:LocalUnit l y):LocalUnit l (x*y):=by
  exact ⟨(basisHome l).mul a.1 b.1,by have :=a.2.1;have :=b.2.1;grind,
    fun O v h=>(a.2.2 O v h).mul v (b.2.2 O v h)⟩

def debt (J:KeysOf l) (x:K):K:=tot J (fun v=>rad (v.read x))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem debt_nil (l:List K) (x:K):debt (l:=l) [] x=0:=rfl
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem debt_cons (v:Dial (Home l)) (J:KeysOf l) (x:K):
    debt (v::J) x=rad (v.read x)+debt J x:=rfl
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem debt_append (J₁ J₂:KeysOf l) (x:K):debt (J₁++J₂) x=debt J₁ x+debt J₂ x:=by
  induction J₁ with
  | nil=>rw [List.nil_append,debt_nil];grind
  | cons v t ih=>rw [List.cons_append,debt_cons,debt_cons,ih];grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem debt_tick (J₁ J₂:KeysOf l) (v:Dial (Home l)) (x:K):
    debt (J₁++v::J₂) x=rad (v.read x)+debt (J₁++J₂) x:=by
  rw [debt_append,debt_cons,debt_append];grind

theorem debt_nonneg (J:KeysOf l) (x:K):0≤debt J x:=by
  induction J with
  | nil=>rw [debt_nil];grind
  | cons v t ih=>rw [debt_cons];unfold rad;grind

theorem debt_point (m:v₁∈J) (x:K):rad (v₁.read x)≤debt J x:=by
  obtain ⟨j,k,rfl⟩:=List.mem_iff_append.mp m
  rw [debt_tick]
  have :=debt_nonneg (j++k) x
  grind

theorem debt_all (b:∀v∈J,rad (v.read x)≤y):debt J x≤J.length*y:=by
  induction J with
  | nil=>rw [debt_nil,List.length_nil];grind
  | cons v t ih=>
    have :=ih (fun _ i=>b _ (by simp [i]))
    have :=b v (by simp)
    rw [debt_cons,List.length_cons,Semiring.natCast_succ];grind

theorem debt_inv (J:KeysOf l) (h:Home l x) (r:x≠0):debt J (x⁻¹)=debt J x:=by
  induction J with
  | nil=>rfl
  | cons v t ih=>
    rw [debt_cons,debt_cons,ih,v.invert (basisHome l) h r];unfold rad;grind
theorem debt_mul (J:KeysOf l) (a:Home l x) (b:Home l y) (n₀:x≠0) (m₀:y≠0):
    debt J (x*y)≤debt J x+debt J y:=by
  induction J with
  | nil=>rw [debt_nil,debt_nil,debt_nil];grind
  | cons v t ih=>
    rw [debt_cons,debt_cons,debt_cons,v.mult a b n₀ m₀];unfold rad;grind

def ProperBox (J:KeysOf l):Prop:=∀z:K,∃m:List K,
  ∀x:K,LocalUnit l x→(∀v∈J,rad (v.read x)≤z)→x∈m

theorem ProperBox.sum (p:ProperBox J) (z:K):∃m:List K,
  ∀x:K,LocalUnit l x→debt J x≤z→x∈m:=by
  obtain ⟨m,h⟩:=p z
  exact ⟨m,fun x a b=>h x a (fun _ i=>Std.le_trans (debt_point i _) b)⟩

def Arithmetic (K:Type) [Field K] [LE K] :Prop:=
  ∀l:List K,(∀x∈l,Algebraic K x)→∃J:KeysOf l,ProperBox J

end Beacon
end
end Aperture101.Motion

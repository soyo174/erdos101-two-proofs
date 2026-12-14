import ApertureBeamDebt101
/- Minimal proper lists have units dominating each selected coordinate; no orthogonal projection or unit theorem. -/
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

variable {J J₁ J₂:KeysOf l} {v₁:Dial (Home l)}

def Dominates (J:KeysOf l) (v:Dial (Home l)) (u:K):Prop:=
  LocalUnit l u ∧ debt J u<2*rad (v.read u)

def Leaders (J:KeysOf l):Prop:=∀v∈J,∃u:K,Dominates J v u

theorem ProperBox.trim (p:ProperBox (J₁++v₁::J₂))
    (g:¬∃u:K,Dominates (J₁++v₁::J₂) v₁ u):ProperBox (J₁++J₂):=by
  intro z
  obtain ⟨m,h⟩:=p.sum (2*((J₁++J₂).length*z))
  refine ⟨m,?_⟩
  intro x q f
  have a:¬debt (J₁++v₁::J₂) x<2*rad (v₁.read x):=fun e=>g ⟨_,q,e⟩
  apply h x q
  rw [debt_tick] at a ⊢
  have :=debt_all f
  grind

theorem ProperBox.leading (p:ProperBox J):∃L:KeysOf l,ProperBox L ∧ Leaders L:=by
  have aux (n:Nat) (J:KeysOf l) (p:ProperBox J) (m:J.length≤n):
      ∃L:KeysOf l,ProperBox L ∧ Leaders L:=by
    induction n generalizing J with
    | zero =>
      exact ⟨J,p,fun _ i=>by have :=List.length_pos_of_mem i;omega⟩
    | succ n ih =>
      by_cases h:Leaders J
      · exact ⟨J,p,h⟩
      obtain ⟨v,a⟩:=Classical.not_forall.mp h
      obtain ⟨g,y⟩:=Classical.not_imp.mp a
      obtain ⟨s,t,rfl⟩:=List.mem_iff_append.mp g
      exact ih _ (p.trim y) (by simp at *;omega)
  exact aux J.length J p (Nat.le_refl _)

theorem Leaders.fee (a:Leaders J):∃z:K,0<z ∧
    ∀v∈J,∃u:K,Dominates J v u ∧ rad (v.read u)≤z:=by
  have aux (w:KeysOf l) (sub:w⊆J):∃z:K,0<z ∧
      ∀v∈w,∃u:K,Dominates J v u ∧ rad (v.read u)≤z:=by
    induction w with
    | nil=>exact ⟨1,by grind,by simp⟩
    | cons v t ih=>
      obtain ⟨x,k,h⟩:=ih (fun _ m=>sub (by simp [m]))
      obtain ⟨u,b⟩:=a v (sub (by simp))
      have r:0≤rad (v.read u):=by unfold rad;grind
      refine ⟨x+rad (v.read u),by grind,?_⟩
      intro j m
      rcases List.mem_cons.mp m with e|i
      · subst j;exact ⟨_,b,by grind⟩
      obtain ⟨y,k,f⟩:=h j i
      exact ⟨_,k,by grind⟩
  exact aux J (List.Subset.refl _)

def Lowest (J:KeysOf l) (x:K):Prop:=∀u:K,LocalUnit l u→debt J x≤debt J (x*u)

theorem ProperBox.lowest (p:ProperBox J) (h:Home l x) (m:x≠0):
    ∃u:K,LocalUnit l u ∧ Lowest J (x*u):=by
  obtain ⟨L,b⟩:=p.sum (debt J x+debt J x)
  let Q:=fun u=>LocalUnit l u ∧ debt J (x*u)≤debt J x
  let F:=L.filter fun u=>decide (Q u)
  have good:∀u,Q u→u∈F:=by
    intro u q
    apply List.mem_filter.mpr
    refine ⟨b _ q.1 ?_,decide_eq_true q⟩
    have n:=q.1.2.1
    have k:=(basisHome l).inv h m
    have g:=debt_mul J k ((basisHome l).mul h q.1.1) (by grind) (by grind)
    rw [debt_inv J h m,show x⁻¹*(x*u)=u by grind] at g
    have :=q.2
    grind
  have one:1∈F:=good 1 ⟨LocalUnit.id _,by rw [Semiring.mul_one];grind⟩
  obtain ⟨u,i,g⟩:=sky F (fun u=>-(debt J (x*u))) (by intro e;rw [e] at one;contradiction)
  have u₀:Q u:=_root_.of_decide_eq_true (List.mem_filter.mp i).2
  refine ⟨u,u₀.1,?_⟩
  intro v y
  have r:=u₀.2
  by_cases z:debt J (x*(u*v))≤debt J x
  · have :=g _ (good _ ⟨u₀.1.mul y,z⟩)
    rw [Semiring.mul_assoc];grind
  rw [Semiring.mul_assoc];grind


theorem Lowest.dominant (e:Lowest J x) (s:Home l x) (n:x≠0) (m:v₁∈J)
    (a:Dominates J v₁ y):rad (v₁.read x)≤rad (v₁.read y):=by
  obtain ⟨p,q,rfl⟩:=List.mem_iff_append.mp m
  have w:=a.1
  have d:=a.2
  rw [debt_tick] at d
  have h:=e _ w
  have g:=e _ w.inv
  rw [debt_tick,debt_tick,v₁.mult s w.1 n w.2.1] at h
  rw [debt_tick,debt_tick,v₁.mult s w.inv.1 n w.inv.2.1,v₁.invert (basisHome l) w.1 w.2.1] at g
  have j:=debt_mul (p++q) s w.1 n w.2.1
  have k:=debt_mul (p++q) s w.inv.1 n w.inv.2.1
  rw [debt_inv _ w.1 w.2.1] at k
  unfold rad at *
  grind

theorem ProperBox.round (p:ProperBox J):
    ∃L:KeysOf l,ProperBox L ∧ ∃C:K,0<C ∧
      ∀x:K,Home l x→∃u:K,LocalUnit l u ∧
        (x≠0→∀v∈L,rad (v.read (x*u))≤C):=by
  obtain ⟨L,g,y⟩:=p.leading
  obtain ⟨C,h,k⟩:=y.fee
  refine ⟨L,g,C,h,?_⟩
  intro x s
  by_cases m:x=0
  · exact ⟨_,LocalUnit.id l,fun e=>(e m).elim⟩
  obtain ⟨u,r,a⟩:=g.lowest s m
  refine ⟨_,r,?_⟩
  intro _ v i
  obtain ⟨w,b,j⟩:=k _ i
  have :=r.2.1
  exact Std.le_trans (a.dominant ((basisHome l).mul s r.1) (by grind) i b) j

end Beacon
end
end Aperture101.Motion

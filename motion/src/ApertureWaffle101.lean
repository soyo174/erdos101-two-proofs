import ApertureWhorl101
/- Select one normalized basis, independent of the choice of velocity. Every bounded-grade test of every obstructed velocity is sparse in these coordinates. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (combine combine_apply upper sealedLinear steadied gain drop renew)
open Array101.Abel (box mem_box)

namespace Weft
variable {A₀:Plan K} {w₁:Index q₀→K}


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem rows_two (g:Raw s t X Y W R) (r:Strong s t J) (p:J+2≤s.length):
    2≤t.length:=by
  cases s with
  | nil=>simp at p
  | cons i l=>
    have n:=(List.nodup_cons.mp g.gr.nv).1
    have a:=r (fun j=>j=i)
    have b:count t (Array101.Wave.link (fun j=>j=i))≤t.length:=List.length_filter_le _ _
    have c:count l (fun j=>j=i)=0:=by
      unfold count
      rw [List.filter_eq_nil_iff.mpr (by intro j v;simp;grind)]
      rfl
    have d:count l (fun j=>¬j=i)=l.length:=by
      unfold count
      rw [List.filter_eq_self.mpr (by intro j v;simp;grind)]
    unfold count at c d a
    simp only [List.filter_cons,decide_true,if_true,List.length_cons,not_true_eq_false,decide_false,
      Bool.false_eq_true,if_false,c,d] at a
    unfold count at b
    apply Nat.le_of_not_gt
    intro h
    have e:=Nat.mul_le_mul_left J (show t.length≤1 by omega)
    have f:=Nat.mul_le_mul_left J b
    simp only [List.length_cons] at p
    omega

theorem axis_cap (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (jp:0<J) (dp:0<D) (k m h:Nat):
    ∃N:Nat,0<N ∧ ∀q:Nat,q<h→Axis V R J D k m q N:=by
  induction h with
  | zero=>exact ⟨1,by decide,by intro q h;omega⟩
  | succ h ih=>
    obtain ⟨N,p,f⟩:=ih
    obtain ⟨L,a,g⟩:=exact_axis law cg bar cp rp jp dp k m h
    refine ⟨N+L,by omega,?_⟩
    intro q hq s t X Y U V₀ W W₀ Z σ τ a b c w
    by_cases j:q=h
    · subst q
      exact g (by omega : L≤s.length)
    exact f q (by omega) (by omega : N≤s.length)

theorem chevron (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (jp:0<J) (dp:0<D) (k m:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t X Y W R→Strong s t J→
      ∃a b c:K,c≠0 ∧ Height s t X (shear X Y a b c) (recenter W a b c) ∧
      ∃q:Nat,q+1≤4096*J ∧ ∃Z:V→Fin (q+1+1)→K,∃σ τ:Quad V→Fin (q+1+1)→K,
        Facet s t X (recenter W a b c) Z σ τ J (Array101.Reed.room R 1) ∧
        (∀p,Z p (Fin.succ 0)=shear X Y a b c p) ∧
        ∀{U V₀:V→K} {W₀:Quad V→K×K},compatible t X U V₀ W W₀→
        ¬Motion.unrolled t X Y U V₀→∀F:ChartCoef K,(∃i∈ilist m (7+2*q),F i≠0)→
        D*count t (fun e=>script m F (long7 k X W W₀ σ τ e)=0)<s.length^2:=by
  obtain ⟨N,np,f⟩:=axis_cap law cg bar cp rp jp dp k m (4096*J)
  refine ⟨N+4*J,by omega,?_⟩
  intro s t X Y W w g r
  obtain ⟨a,b,c,z,raw,ht⟩:=Array101.Reed.uplift g (rows_two g r (by omega))
  have rp':0≤Array101.Reed.room R 1:=by unfold Array101.Reed.room;grind
  have raw':Raw s t X (shear X Y a b c) (recenter W a b c) (Array101.Reed.room R 1):=
    ⟨raw.gr,raw.th,raw.sh,raw.gp,fun i v=>(raw.bx i v).widen (by unfold Array101.Reed.room;grind)⟩
  obtain ⟨q,y,Z,σ,τ,d,l⟩:=facet_y cp raw' r (by omega) jp rp' ht
  refine ⟨a,b,c,z,ht,q,y,Z,σ,τ,d,l,?_⟩
  intro U V₀ W₀ h no
  exact f q (by omega) (by omega : N≤s.length) r raw ht z d h no

end Weft
end Ridge
end
end Aperture101.Motion

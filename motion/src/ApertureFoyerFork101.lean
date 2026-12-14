import ApertureFoyerJump101
/- A bad rank or nonsplitting return forces either one new normalized scalar, or a single uniformly unsplittable bounded motion. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

open Array101.Wave (Strong link singlemem budget count_sub)
open Array101.Hol (count select_in)
open Array101.Hol.Physical (sides)
open Array101
open CapVal101 (attends)
variable {d₁ b₁:Nat}

variable {zz:Nat→V→K} {aa:Nat→Fin m→K}

theorem Spans.ranked (h:Spans A ss tt XX' MM) (cp:Supremum K)
    (q:Shadow A ss tt XX YY XX' YY' WW WW' R) (p:Pillars A ss tt XX MM C η):
    A.p (fun n=>depth (ss n) (tt n) (XX n)=m):=by
  have l:=gather (P:=fun n z=>Scalar (tt n) (XX n) z ∧ ∀i∈ss n,Box 2 (z i))
    (Q:=fun n z=>Admits (ss n) (MM n) z 1) A (fun _=>0)
    (fun z u=>h z (q.column u) _ (by grind))
  apply A.more (A.both (A.both q.chart p.exacts) (A.both p.high l))
  rintro n ⟨⟨j,e⟩,v,w⟩
  refine Nat.le_antisymm (Nat.le_of_not_lt ?_) v
  intro lt
  obtain ⟨f,a,b,w₀⟩:=extra cp j.1 e lt
  obtain ⟨c,t⟩:=w _ ⟨a,b⟩
  exact w₀ c t

theorem fork (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (u:Courtyard A ss tt XX' YY' WW' B d₁)
    (no:¬A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)=m)):
    (∃z,Jump A ss tt XX' MM z) ∨
    ∃rr:Nat→Mode V K,∃θ ε:K,Block A ss tt XX' YY' WW' rr θ ε ∧
      A.p (fun n=>Fits (tt n) (XX n) (WW n) (rr n) ∧
        (∀h Z,Rep (tt n) (XX n) (XX n) (YY n) h Z→
          ¬Size (ss n) (reset (rr n) h 1) 1) ∧
        ¬Opens (ss n) (MM n) (XX n) (YY n) (rr n) 1):=by
  by_cases y:Spans A ss tt XX' MM
  · right
    have fail:A.p (fun n=>¬Full (tt n) (XX n) (YY n) (WW n)):=
      (A.side _).resolve_left (fun z=>no (A.both z (y.ranked cp q p)))
    let Q:=fun n (r:Mode V K)=>Fits (tt n) (XX n) (WW n) r ∧ Size (ss n) r 2 ∧
      ∀h Z,Rep (tt n) (XX n) (XX n) (YY n) h Z→¬Size (ss n) (reset r h 1) 1
    have v (n:Nat):∃r,(Ridge.Hull.Chart (ss n) (tt n) (XX n) (YY n) (WW n) ∧
        ¬Full (tt n) (XX n) (YY n) (WW n))→Q n r:=by
      by_cases k:∃r,Q n r
      · exact ⟨_,fun _=>k.choose_spec⟩
      exact ⟨⟨fun _=>0,fun _=>0⟩,fun z=>(k (witness cp z.1 z.2)).elim⟩
    obtain ⟨rr,d⟩:=Classical.axiomOfChoice v
    have o:A.p (fun n=>Q n (rr n)):=A.more (A.both q.chart fail) d
    have z:A.p (fun n=>¬Opens (ss n) (MM n) (XX n) (YY n) (rr n) 1):=by
      apply A.more (A.both o p.exacts)
      rintro n ⟨a,j⟩ r
      obtain ⟨h,Z,g,l⟩:=r.rep j
      exact a.2.2 h Z g l
    obtain ⟨θ,_,h⟩:=halve K
    have l:Rift A ss tt XX' YY' WW' rr θ:=by
      refine ⟨h,A.more o (fun _ k=>k.2.1),q.velocity (A.more o (fun _ k=>⟨k.1,k.2.1⟩)),?_⟩
      intro B b
      obtain ⟨ε,l,f⟩:=q.reserve cp y b h
      exact ⟨ε,l,A.more (A.both z f) (fun _ k w=>k.1 (k.2 _ w))⟩
    obtain ⟨ε,b⟩:=l.block u
    exact ⟨rr,θ,ε,b,A.more (A.both o z) (fun _ j=>⟨j.1.1,j.1.2.2,j.2⟩)⟩
  exact .inl (jump cp q p y)

end Foyer
end
end Aperture101.Motion

import ApertureFoyerBreach101
/- One normalized sequence simultaneously resists arbitrary coefficient choices on the frozen frame and bounded approximately scalar triples on the near table. -/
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

/-- A fixed near motion with a half-unit gap, with no frame in the definition. -/
structure Rift (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (WW:Nat→Quad V→K×K) (rr:Nat→Mode V K) (θ:K):Prop where
  half:θ+θ=1
  size:A.p (fun n=>Size (ss n) (rr n) 2)
  near:Flicker A ss tt XX WW rr
  breach:∀B:K,0≤B→∃ε:K,0<ε ∧ A.p (fun n=>
    ¬Deflated (ss n) (tt n) (XX n) (YY n) (rr n) B ε θ)

/-- Even if the dimensions vary across a family of inputs, the escaping
sequence does not depend on which bounded candidates are later tested. -/
theorem rift (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1))
    (no:¬A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)=m)):
    ∃rr:Nat→Mode V K,∃θ:K,Rift A ss tt XX' YY' WW' rr θ ∧
      A.p (fun n=>Fits (tt n) (XX n) (WW n) (rr n) ∧
        (∀h Z,Rep (tt n) (XX n) (XX n) (YY n) h Z→
          ¬Size (ss n) (reset (rr n) h 1) 1) ∧
        ¬Opens (ss n) (MM n) (XX n) (YY n) (rr n) 1):=by
  have y:Spans A ss tt XX' MM:=(lower p.clean (p.soft q) b).spans
  have fail:A.p (fun n=>¬Full (tt n) (XX n) (YY n) (WW n)):=by
    refine (A.side _).resolve_left ?_
    exact fun z=>no (A.both z (q.rank_exact cp p b))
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
  refine ⟨rr,θ,⟨h,A.more o (fun _ k=>k.2.1),
    q.velocity (A.more o (fun _ k=>⟨k.1,k.2.1⟩)),?_⟩,
    A.more (A.both o z) (fun _ j=>⟨j.1.1,j.1.2.2,j.2⟩)⟩
  intro B b
  obtain ⟨ε,l,f⟩:=q.reserve cp y b h
  exact ⟨ε,l,A.more (A.both z f) (fun _ k w=>k.1 (k.2 _ w))⟩

end Foyer
end
end Aperture101.Motion

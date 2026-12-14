import ApertureFoyerReturnKey101
/- A soft quotient that is spanned at infinity gives a finite tolerance at each fixed norm cap. -/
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

def Capped (s:List V) (t:List (Quad V)) (X f:V→K) (C ε:K):Prop:=
  (∀i∈s,Box C (f i)) ∧ ∃S,Soft t X f S ε

theorem Spans.uniform (h:Spans A ss tt XX MM) (cp:Supremum K)
    (cc:0≤C) (ep:0<ε):
    ∃δ:K,0<δ ∧ A.p (fun n=>∀f,Capped (ss n) (tt n) (XX n) f C δ→
      Admits (ss n) (MM n) f ε):=by
  apply Classical.byContradiction
  intro no
  let Q:=fun n j f=>Capped (ss n) (tt n) (XX n) f C (tiny K j) ∧
    ¬Admits (ss n) (MM n) f ε
  have all (j:Nat):A.p (fun n=>∃f,Q n j f):=by
    refine (A.side _).resolve_right ?_
    intro z
    refine no ⟨_,tiny_pos K j,A.more z ?_⟩
    intro n b f g
    exact Classical.byContradiction (fun k=>b ⟨_,g,k⟩)
  obtain ⟨f,v⟩:=Meridian.diagonal (fun _:V=>(0:K)) Q all
  have u:Faint A ss tt XX f:=by
    refine ⟨⟨C,cc,A.more (v 0) ?_⟩,?_⟩
    · rintro n ⟨j,_,p,_⟩
      exact p.1
    intro η a
    obtain ⟨j,b⟩:=tiny_after cp a
    apply A.more (v j)
    rintro n ⟨k,d,⟨_,w,y⟩,_⟩
    exact ⟨w,y.widen (by have:=b k d;grind)⟩
  obtain ⟨n,⟨j,_,_,w⟩,g⟩:=Ultra.exists_at (A.both (v 0) (h _ u _ ep))
  exact w g

def Deflated (s:List V) (t:List (Quad V)) (X Y:V→K)
    (r:Mode V K) (C ε θ:K):Prop:=
  ∃a b z:V→K,Capped s t X a C ε ∧ Capped s t X b C ε ∧ Capped s t X z C ε ∧
  ∀i∈s,Box θ (r.u i-(a i+X i*z i)) ∧ Box θ (r.v i-(b i+Y i*z i))

end Foyer
end
end Aperture101.Motion

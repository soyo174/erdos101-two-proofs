import ApertureFoyerAttach101
/- Transfer bounded soft columns and near motions under any injection defined only on the current list of labels; no fixed ambient bijection is needed. -/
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

variable {NN:Nat→V→Fin k→K} {ZZ:Nat→V→Fin m→K} {dd:Nat→K}
open Burst.Meter (trio facade leadIn leadIn_eta facade_dot Checkpoint ballotBox tailBox)

variable {XX₀ YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}

variable {GG:Nat→V→Fin m→K}

variable {ss₁:Nat→List I} {tt₁:Nat→List (Quad I)}
  {XX₁ YY₁:Nat→I→K} {WW₁:Nat→Quad I→K×K}
  {φ:Nat→V→I} {uu:Nat→I→K} {rr₂:Nat→Mode I K}

structure ImageAt (s:List V) (t:List (Quad V)) (X Y:V→K) (W:Quad V→K×K)
    (ρ:V→I) (s₁:List I) (t₁:List (Quad I)) (X₁ Y₁:I→K) (W₁:Quad I→K×K):Prop where
  accurate:Accurate s ρ
  seen:Seen s t
  labels:s₁=s.map ρ
  rows:t₁=t.map (rename ρ)
  rawX:X=X₁ ∘ ρ
  rawY:Y=Y₁ ∘ ρ
  rawW:W=W₁ ∘ rename ρ

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Faint.image (h:Faint A ss₁ tt₁ XX₁ uu)
    (q:A.p (fun n=>ImageAt (ss n) (tt n) (XX n) (YY n) (WW n)
      (φ n) (ss₁ n) (tt₁ n) (XX₁ n) (YY₁ n) (WW₁ n))):
    Faint A ss tt XX (fun n=>uu n ∘ φ n):=by
  obtain ⟨⟨B,p,b⟩,e⟩:=h
  refine ⟨⟨B,p,?_⟩,?_⟩
  · apply A.more (A.both q b)
    rintro n ⟨j,v⟩ i m
    exact v _ (j.labels.symm ▸ List.mem_map_of_mem m)
  intro ε ep
  apply A.more (A.both q (e ε ep))
  rintro n ⟨j,S,w⟩
  refine ⟨S ∘ rename (φ n),?_⟩
  intro e m i
  have l:rename (φ n) e ∈ tt₁ n:=by rw [j.rows]; exact List.mem_map_of_mem m
  rw [j.rawX]
  simpa only [renamed,Function.comp_apply] using w _ l i

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Flicker.send (h:Flicker A ss tt XX WW rr₁)
    (q:A.p (fun n=>ImageAt (ss n) (tt n) (XX n) (YY n) (WW n)
      (φ n) (ss₁ n) (tt₁ n) (XX₁ n) (YY₁ n) (WW₁ n)))
    (b:∀n,Accurate (ss n) (φ n)→∀i∈ss n,
      (rr₂ n).u (φ n i)=(rr₁ n).u i ∧ (rr₂ n).v (φ n i)=(rr₁ n).v i):
    Flicker A ss₁ tt₁ XX₁ WW₁ rr₂:=by
  obtain ⟨⟨B,p,l⟩,e⟩:=h
  refine ⟨⟨B,p,?_⟩,?_⟩
  · apply A.more (A.both q l)
    rintro n ⟨j,v⟩ i m
    rw [j.labels] at m
    obtain ⟨k,y,rfl⟩:=List.mem_map.mp m
    rw [(b n j.accurate _ y).1,(b n j.accurate _ y).2]
    exact v _ y
  intro ε ep
  apply A.more (A.both q (e ε ep))
  rintro n ⟨j,S,w⟩
  have lift (f:Quad I):∃z:K×K,f∈tt₁ n→∀i:Role,
      Box ε ((rr₂ n).v (name i f)-(WW₁ n f).1*(rr₂ n).u (name i f)-
        (z.1*XX₁ n (name i f)+z.2)):=by
    by_cases y:f∈tt₁ n
    · rw [j.rows] at y
      obtain ⟨g,o,rfl⟩:=List.mem_map.mp y
      refine ⟨S g,?_⟩
      intro _ i
      have r:=b n j.accurate _ (j.seen _ o i)
      rw [renamed,r.1,r.2]
      have d:=w _ o i
      rw [j.rawX,j.rawW] at d
      exact d
    exact ⟨(0,0),fun z=>(y z).elim⟩
  exact ⟨fun f=>(lift f).choose,fun f v=>(lift f).choose_spec v⟩


omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Unwinds.image (h:Unwinds A ss₁ tt₁ XX₁ YY₁ WW₁)
    (q:A.p (fun n=>ImageAt (ss n) (tt n) (XX n) (YY n) (WW n)
      (φ n) (ss₁ n) (tt₁ n) (XX₁ n) (YY₁ n) (WW₁ n))):
    Unwinds A ss tt XX YY WW:=by
  intro r l
  have one (n:Nat):∃v:Mode I K,Accurate (ss n) (φ n)→∀i∈ss n,
      v.u (φ n i)=(r n).u i ∧ v.v (φ n i)=(r n).v i:=by
    by_cases j:Accurate (ss n) (φ n)
    · obtain ⟨a,c⟩:=spread j (r n).u
      obtain ⟨b,w⟩:=spread j (r n).v
      exact ⟨⟨a,b⟩,fun _ i m=>⟨c i m,w i m⟩⟩
    exact ⟨⟨fun _=>0,fun _=>0⟩,fun x=>(j x).elim⟩
  obtain ⟨v,w⟩:=Classical.axiomOfChoice one
  obtain ⟨a,b,c,p₁,p₂,p₃,g⟩:=h v (l.send q w)
  refine ⟨_,_,_,p₁.image q,p₂.image q,p₃.image q,?_⟩
  intro ε ep
  apply A.more (A.both q (g ε ep))
  rintro n ⟨j,u⟩ i m
  have o:=w n j.accurate i m
  have f:=u (φ n i) (by rw [j.labels]; exact List.mem_map_of_mem m)
  rw [j.rawX,j.rawY,←o.1,←o.2]
  exact f

end Foyer
end
end Aperture101.Motion

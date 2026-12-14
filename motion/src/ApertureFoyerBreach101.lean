import ApertureFoyerNearSpan101
/- Uniform one-half refusal of every bounded approximately unrolled motion in the moving chart. -/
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

theorem recover_half (e:γ*(R+B+1)=θ) (v:θ+θ=1)
    (j:Box R x) (w:Box B z)
    (p:Box θ (y-(a+b*z))) (r:Box γ (x-b)) (q:Box γ (a-c)) (u:Box γ (z-d)):
    Box 1 (y-(c+x*d)):=by
  have m:=r.prod w
  have n:=u.prod j
  unfold Box at *
  grind only

theorem Deflated.opens (p:Deflated s t X' Y' r B ε θ)
    (v:θ+θ=1) (e:γ*(R+B+1)=θ)
    (h:∀i∈s,Box R (X i) ∧ Box R (Y i))
    (j:Offset s t X Y X' Y' W W' γ)
    (a:∀f,Capped s t X' f B ε→Admits s M f γ):
    Opens s M X Y r 1:=by
  obtain ⟨x,y,z,f,g,k,p⟩:=p
  obtain ⟨d,d₀⟩:=a _ f
  obtain ⟨b,b₀⟩:=a _ g
  obtain ⟨c,c₀⟩:=a _ k
  refine ⟨d,b,c,?_⟩
  intro i m
  obtain ⟨x₁,x₂⟩:=h _ m
  obtain ⟨y₁,y₂⟩:=j.1 _ m
  obtain ⟨z₁,z₂⟩:=p _ m
  exact ⟨recover_half e v x₁ (k.1 _ m) z₁ y₁ (d₀ _ m) (c₀ _ m),
    recover_half e v x₂ (k.1 _ m) z₂ y₂ (b₀ _ m) (c₀ _ m)⟩

theorem Shadow.reserve (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (cp:Supremum K) (p:Spans A ss tt XX' MM) (bc:0≤B) (v:θ+θ=1):
    ∃ε:K,0<ε ∧ A.p (fun n=>∀r,Deflated (ss n) (tt n) (XX' n) (YY' n) r B ε θ→
        Opens (ss n) (MM n) (XX n) (YY n) r 1):=by
  have:=q.pos
  obtain ⟨γ,g,w⟩:=scale_down (show 0<R+B+1 by grind) (show 0<θ by grind)
  obtain ⟨ε,z,h⟩:=p.uniform cp bc g
  refine ⟨ε,z,A.more (A.both (A.both q.size (q.toll _ g)) h) ?_⟩
  rintro n ⟨⟨i,k⟩,j⟩ r u
  exact u.opens v w i k j

theorem Shadow.rank_exact (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (cp:Supremum K) (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1)):
    A.p (fun n=>depth (ss n) (tt n) (XX n)=m):=by
  have y:Spans A ss tt XX' MM:=(lower p.clean (p.soft q) b).spans
  have l:=gather (P:=fun n z=>Scalar (tt n) (XX n) z ∧ ∀i∈ss n,Box 2 (z i))
    (Q:=fun n z=>Admits (ss n) (MM n) z 1) A (fun _=>0)
    (fun z u=>y z (q.column u) _ (by grind))
  apply A.more (A.both (A.both q.chart p.exacts) (A.both p.high l))
  rintro n ⟨⟨h,e⟩,v,w⟩
  refine Nat.le_antisymm (Nat.le_of_not_lt ?_) v
  intro lt
  obtain ⟨f,a,b,w₀⟩:=extra cp h.1 e lt
  obtain ⟨c,t⟩:=w _ ⟨a,b⟩
  exact w₀ c t

end Foyer
end
end Aperture101.Motion

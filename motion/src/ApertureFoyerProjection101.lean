import ApertureFoyerShadow101
/- Pass three scalar approximants to the same exact decomposition in the frozen chart. Only the denominator column needs a size bound in this comparison. -/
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

def Spans (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX:Nat→V→K) (MM:Nat→V→Fin m→K):Prop:=
  ∀f,Faint A ss tt XX f→∀δ:K,0<δ→A.p (fun n=>Admits (ss n) (MM n) (f n) δ)

def Unwinds (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY:Nat→V→K) (WW:Nat→Quad V→K×K):Prop:=
  ∀r,Flicker A ss tt XX WW r→∃a b c:Nat→V→K,
    Faint A ss tt XX a ∧ Faint A ss tt XX b ∧ Faint A ss tt XX c ∧
    ∀δ:K,0<δ→A.p (fun n=>∀i∈ss n,
      Box δ ((r n).u i-(a n i+XX n i*c n i)) ∧
      Box δ ((r n).v i-(b n i+YY n i*c n i)))

theorem substitute (e:δ*(R+C+2)=1) (j:Box R x) (w:Box C z)
    (p:Box δ (y-(a+b*z))) (r:Box δ (x-b)) (q:Box δ (a-c)) (u:Box δ (z-d)):
    Box 1 (y-(c+x*d)):=by
  have m:=r.prod w
  have n:=u.prod j
  unfold Box at *
  grind only

theorem Shadow.opens (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Spans A ss tt XX' MM) (u:Unwinds A ss tt XX' YY' WW')
    (v:Flicker A ss tt XX' WW' rr₁):
    A.p (fun n=>Opens (ss n) (MM n) (XX n) (YY n) (rr₁ n) 1):=by
  obtain ⟨a,b,c,f,g,y,h⟩:=u _ v
  obtain ⟨C,cp,cz⟩:=y.1
  have:=q.pos
  obtain ⟨δ,dp,w⟩:=scale_down (show (0:K)<R+C+2 by grind) (show (0:K)<1 by grind)
  have j:=A.both (p _ f _ dp) (A.both (p _ g _ dp) (p _ y _ dp))
  have l:=A.both (A.both q.size cz) (A.both (h _ dp) (q.toll _ dp))
  apply A.more (A.both j l)
  rintro n ⟨⟨⟨d,d₀⟩,⟨e,e₀⟩,k,k₀⟩,⟨x,r⟩,t,s⟩
  refine ⟨d,e,k,?_⟩
  intro i m
  obtain ⟨x₁,x₂⟩:=x i m
  obtain ⟨y₁,y₂⟩:=s.1 i m
  obtain ⟨z₁,z₂⟩:=t i m
  exact ⟨substitute w x₁ (r _ m) z₁ y₁ (d₀ _ m) (k₀ _ m),
    substitute w x₂ (r _ m) z₂ y₂ (e₀ _ m) (k₀ _ m)⟩

theorem Shadow.finish (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (h:A.p (fun n=>∀j,Scalar (tt n) (XX n) (fun i=>MM n i j)))
    (p:Spans A ss tt XX' MM) (u:Unwinds A ss tt XX' YY' WW'):
    A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)≤m):=
  certify cp q.chart h (fun z b=>p z (q.column b) _ (by grind))
    (fun _ r=>q.opens p u (q.velocity r))

end Foyer
end
end Aperture101.Motion

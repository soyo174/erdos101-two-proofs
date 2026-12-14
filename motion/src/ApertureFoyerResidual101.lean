import ApertureFoyerCertificates101
/- Changing the physical drawing by δ changes the row residual by at most 4δ for bounded scalar columns, 10δ for bounded velocities. No degree or incidence-density input. -/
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

def Offset (s:List V) (t:List (Quad V)) (X Y X' Y':V→K)
    (W W':Quad V→K×K) (δ:K):Prop:=
  (∀i∈s,Box δ (X i-X' i) ∧ Box δ (Y i-Y' i)) ∧
  ∀e∈t,Box δ ((W e).1-(W' e).1)

theorem tilt_cap (j:x+1≤y) (u:Box R (a*x+b)) (v:Box R (a*y+b)):
    Box (2*R) a:=by
  by_cases p:0≤a
  · have k:=OrderedRing.mul_le_mul_of_nonneg_left j p
    unfold Box at *
    grind
  have k:=OrderedRing.mul_le_mul_of_nonneg_left j (show 0≤ -a by grind)
  unfold Box at *
  grind

theorem scalar_soft (q:Ridge.Hull.Chart s t X Y W)
    (z:Scalar t X f) (b:∀i∈s,Box 2 (f i)) (j:Offset s t X Y X' Y' W W' δ):
    ∃S,Soft t X' f S (δ*4):=by
  obtain ⟨a,c,h⟩:=z
  refine ⟨fun e=>(a e,c e),?_⟩
  intro e m i
  have k (o:Role):Box 2 (a e*X (name o e)+c e):=by
    rw [←h e m o]
    exact b _ (q.1 _ m o)
  have w:Box 4 (a e):=by
    have u:=k .A
    have v:=k .B
    simp only [name] at u v
    rw [show (4:K)=2*2 by grind]
    exact tilt_cap (q.2.1 _ m _ m).1 u v
  have r:=((j.1 _ (q.1 _ m i)).1).prod w
  simp only
  rw [h _ m i,show a e*X (name i e)+c e-(a e*X' (name i e)+c e)=
      (X (name i e)-X' (name i e))*a e by grind]
  exact r

theorem motion_near (q:Ridge.Hull.Chart s t X Y W)
    (b:∀e∈t,Box 1 (W e).1) (l:Fits t X W r) (u:Size s r 2)
    (j:Offset s t X Y X' Y' W W' δ):
    ∃S,Near t X' r.u r.v W' S (δ*10):=by
  obtain ⟨S,h⟩:=l
  refine ⟨S,?_⟩
  intro e m i
  have k (o:Role):Box 4 ((S e).1*X (name o e)+(S e).2):=by
    obtain ⟨y,v⟩:=u _ (q.1 _ m o)
    have w:=(b _ m).prod y
    rw [←h _ m o]
    unfold Box at *
    grind
  have w:Box 8 (S e).1:=by
    have y:=k .A
    have v:=k .B
    simp only [name] at y v
    rw [show (8:K)=2*4 by grind]
    exact tilt_cap (q.2.1 _ m _ m).1 y v
  have r₀:=((j.1 _ (q.1 _ m i)).1).prod w
  have r₁:=(j.2 _ m).prod (u _ (q.1 _ m i)).1
  have:=h _ m i
  unfold Box at *
  grind only

end Foyer
end
end Aperture101.Motion

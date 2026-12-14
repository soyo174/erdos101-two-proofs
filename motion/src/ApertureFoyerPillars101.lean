import ApertureFoyerDimension101
/- From bounded true columns and a single finite tolerance test to independence in the bounded soft scalar quotient. -/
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

structure Pillars (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V)) (XX:Nat→V→K)
    (MM:Nat→V→Fin m→K) (C η:K):Prop where
  positive:0<η
  cap:0<C
  exacts:A.p (fun n=>∀j,Scalar (tt n) (XX n) (fun i=>MM n i j))
  size:A.p (fun n=>∀i∈ss n,∀j,Box C (MM n i j))
  test:A.p (fun n=>∀a:Fin m→K,(∀i∈ss n,Box η (dot (MM n i) a))→∀j,Box 1 (a j))

variable {η:K}

theorem Pillars.clean (p:Pillars A ss tt XX MM C η):Clean A ss MM:=by
  intro a h j
  apply Classical.byContradiction
  intro no
  let c:=2*(a j)⁻¹
  have v:0<rad c+1:=by have:=Burst.mag_nonneg c;grind
  obtain ⟨δ,k,w⟩:=scale_down v p.positive
  obtain ⟨n,b,u⟩:=Ultra.exists_at (A.both p.test (h _ k))
  have q:∀i∈ss n,Box η (dot (MM n i) (fun j=>c*a j)):=by
    intro i y
    rw [(dot_linear _).scale]
    have z:Box (rad c+1) c:=by rw [←Net.rad_box];grind
    have m:=z.prod (u _ y)
    rw [show (rad c+1)*δ=η by grind] at m
    exact m
  have z:Box 1 (c*a j):=b _ q j
  have:=Field.inv_mul_cancel no
  unfold c Box at z
  grind

theorem scalar_close (q:Ridge.Hull.Chart s t X Y W)
    (z:Scalar t X f) (b:∀i∈s,Box C (f i)) (j:Offset s t X Y X' Y' W W' δ):
    ∃S,Soft t X' f S (δ*(2*C)):=by
  obtain ⟨a,c,h⟩:=z
  refine ⟨fun e=>(a e,c e),?_⟩
  intro e m i
  have k (o:Role):Box C (a e*X (name o e)+c e):=by
    rw [←h e m o]
    exact b _ (q.1 _ m o)
  have w:Box (2*C) (a e):=by
    have u:=k .A
    have v:=k .B
    simp only [name] at u v
    exact tilt_cap (q.2.1 _ m _ m).1 u v
  have r:=((j.1 _ (q.1 _ m i)).1).prod w
  simp only
  rw [h _ m i,show a e*X (name i e)+c e-(a e*X' (name i e)+c e)=
      (X (name i e)-X' (name i e))*a e by grind]
  exact r

theorem Pillars.soft (p:Pillars A ss tt XX MM C η)
    (q:Shadow A ss tt XX YY XX' YY' WW WW' R) (j:Fin m):
    Faint A ss tt XX' (fun n i=>MM n i j):=by
  have b:=p.cap
  refine ⟨⟨C,by grind,A.more p.size (fun _ h _ m=>h _ m j)⟩,?_⟩
  intro ε ep
  obtain ⟨δ,k,w⟩:=scale_down (show 0<2*C by grind) ep
  rw [←w]
  apply A.more (A.both q.chart (A.both p.exacts (A.both p.size (q.toll _ k))))
  rintro n ⟨v,y,l,g⟩
  exact scalar_close v (y j) (fun i w=>l i w j) g

theorem Pillars.thick (p:Pillars A ss tt XX MM C η)
    (q:Shadow A ss tt XX YY XX' YY' WW WW' R):Thick A ss tt XX' m:=
  ⟨_,p.clean,p.soft q⟩

theorem rigid (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1))
    (u:Unwinds A ss tt XX' YY' WW'):
    A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)≤m):=
  q.finish cp p.exacts (lower p.clean (p.soft q) b).spans u

end Foyer
end
end Aperture101.Motion

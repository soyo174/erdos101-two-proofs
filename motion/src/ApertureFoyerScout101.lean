import ApertureFoyerBlock101
/- Normalize a missing soft column at one common radius along the ultrafilter. The approximant coefficients can be arbitrary. -/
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

theorem scout (cp:Supremum K) (no:¬Spans A ss tt XX MM):
    ∃z:Nat→V→K,∃δ:K,∃a:Nat→Fin m→K,Faint A ss tt XX z ∧ 0<δ ∧
      A.p (fun n=>(∀i∈ss n,Box (2*δ) (z n i-dot (MM n i) (a n))) ∧
        Excess (ss n) (MM n) (fun i=>δ⁻¹*(z n i-dot (MM n i) (a n)))):=by
  obtain ⟨z,g⟩:=Classical.not_forall.mp no
  have u:Faint A ss tt XX z:=Classical.byContradiction (fun p=>g (fun h=>(p h).elim))
  let P:=fun d:K=>A.p (fun n=>Admits (ss n) (MM n) (z n) d)
  have l:∃d:K,0<d ∧ ¬P d:=by
    apply Classical.byContradiction
    intro h
    exact g (fun _ d p=>Classical.byContradiction (fun b=>h ⟨d,p,b⟩))
  obtain ⟨R,_,r⟩:=u.1
  have b:∀d:K,¬P d→d≤R:=by
    intro d p
    apply Classical.byContradiction
    intro h
    apply p
    apply A.more r
    intro n v
    refine ⟨fun _=>0,?_⟩
    intro i m
    rw [(dot_linear _).zero]
    have:=v _ m
    unfold Box at *
    grind
  obtain ⟨δ,d,n,h⟩:=fence cp P l ⟨R,b⟩
  have v (k:Nat):∃a:Fin m→K,Admits (ss k) (MM k) (z k) (2*δ)→
      ∀i∈ss k,Box (2*δ) (z k i-dot (MM k i) a):=by
    by_cases w:Admits (ss k) (MM k) (z k) (2*δ)
    · exact ⟨_,fun _=>w.choose_spec⟩
    exact ⟨fun _=>0,fun q=>(w q).elim⟩
  obtain ⟨a,w⟩:=Classical.axiomOfChoice v
  have x:= (A.side (fun k=>Admits (ss k) (MM k) (z k) δ)).resolve_left n
  refine ⟨z,δ,a,u,d,A.more (A.both h x) ?_⟩
  rintro k ⟨i,j⟩
  refine ⟨w _ i,?_⟩
  intro v p
  apply j
  refine ⟨fun t=>a k t+δ*v t,?_⟩
  intro l y
  have f:=normalize_undo (x:=z k l) (y:=dot (MM k l) (a k)) (z:=dot (MM k l) v)
    d (by simpa only [Semiring.one_mul] using p l y)
  rw [dot_linear _ (a k) v δ]
  unfold Box at *
  grind only

theorem Faint.reduce (u:Faint A ss tt XX zz) (v:Faint A ss tt XX rr) (c:K)
    (sz:A.p (fun n=>∀i∈ss n,Box 2 (c*(zz n i-rr n i)))):
    Faint A ss tt XX (fun n i=>c*(zz n i-rr n i)):=by
  refine ⟨⟨2,by grind,sz⟩,?_⟩
  intro ε ep
  obtain ⟨δ,d,f⟩:=scale_down (show 0<2*(rad c+1) by have:=Burst.mag_nonneg c;grind) ep
  apply A.more (A.both (u.2 _ d) (v.2 _ d))
  rintro n ⟨⟨S,h⟩,T,i⟩
  refine ⟨fun e=>(c*((S e).1-(T e).1),c*((S e).2-(T e).2)),?_⟩
  intro e m o
  have z:=h e m o
  have r:=i e m o
  have x:Box (rad c+1) c:=by rw [←rad_box];grind
  have a:=z.prod x
  have b:=r.prod x
  dsimp only
  unfold Box at *
  grind only

theorem Shadow.combo (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:A.p (fun n=>∀j,Scalar (tt n) (XX n) (fun i=>MM n i j)))
    (c:0<C) (h:A.p (fun n=>∀i∈ss n,Box C (dot (MM n i) (aa n)))):
    Faint A ss tt XX' (fun n i=>dot (MM n i) (aa n)):=by
  refine ⟨⟨C,by grind,h⟩,?_⟩
  intro ε ep
  obtain ⟨δ,d,f⟩:=scale_down (show 0<2*C by grind) ep
  rw [←f]
  apply A.more (A.both (A.both q.chart p) (A.both h (q.toll _ d)))
  rintro n ⟨⟨a,b⟩,y,z⟩
  have v:=of_dot (Harp.scalar (tt n) (XX n))
    ⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩ b (aa n)
  exact scalar_close a v y z

end Foyer
end
end Aperture101.Motion

import ApertureSalmon101
/- A parallel redrawing on a large raw configuration is a homothety, on every expanding table. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

open Array101.Bird (Travel still)

def homothety (σ:List V) (X Y U₁ U₂:V→K):Prop:=
  ∃a b c:K,∀i∈σ,U₁ i=a*X i+b ∧ U₂ i=a*Y i+c

def residual (a b c:K) (X Y U₁ U₂:V→K) (i:V):Jet K:=
  ⟨U₁ i-(a*X i+b),U₂ i-(a*Y i+c),0,0⟩

theorem residual_ok {i:V}:
    still (residual a b c X Y U₁ U₂) i↔U₁ i=a*X i+b ∧ U₂ i=a*Y i+c:=by
  simp only [Array101.Bird.still,residual]
  grind

variable [LE K]

theorem travel (r:Raw σ E X Y W R) (g:Redraw E W U₁ U₂ ν) (a b c:K):
    Travel E X W (residual a b c X Y U₁ U₂):=by
  refine ⟨?_,fun _ _ _ _=>⟨rfl,rfl⟩⟩
  intro e he
  refine ⟨0,ν e-a*(W e).2-c+(W e).1*b,0,0,?_⟩
  intro o
  have h:=g e he o
  have t:=r.sh _ he _ (chosen o e)
  simp only [residual]
  rw [h,t];grind

theorem scaled (j:Strong σ E J) (r:Raw σ E X Y W R)
    (g:Redraw E W U₁ U₂ ν) {A B:Quad V→K} (h:Lift E X U₁ A B)
    (all:∀e∈E,A e=a) (p:0<σ.length):homothety σ X Y U₁ U₂:=by
  obtain ⟨i,hi⟩:=List.exists_mem_of_ne_nil σ (List.ne_nil_of_length_pos p)
  have m:Lift E X U₁ (fun _=>a) B:=by
    intro e he o
    rw [h _ he o,all _ he]
  have n:Lift E Y U₂ (fun _=>a) (fun e=>ν e+(W e).1*B e-a*(W e).2):=by
    intro e he o
    have u:=g _ he o
    have v:=r.sh _ he _ (chosen o e)
    rw [u,v,m _ he o];grind
  exact ⟨a,_,_,fun p z=>⟨linearized j m hi p z,linearized j n hi p z⟩⟩

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem rigid (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) {d:Nat} (dp:0<d) (J:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ν:Quad V→K},N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      σ.length^2≤d*E.length→Redraw E W U₁ U₂ ν→homothety σ X Y U₁ U₂:=by
  let b:=2*(2*d)
  have p:0<2*d:=by omega
  have q:0<b:=by unfold b;omega
  obtain ⟨n,np,t⟩:=bundle law cg bar cp R d
  obtain ⟨m,mp,f⟩:=forced law cg bar cp rp p q
  obtain ⟨k,h⟩:=Array101.Bird.motion law cg bar cp R J b q
  refine ⟨n+k+b*(m+b+1),by omega,?_⟩
  intro σ E X Y U₁ U₂ W ν large r j den g
  obtain ⟨u,us,F,fe,ru,su,du,ju,l⟩:=t (by omega) r den g
  have ord:b*(m+b+1)≤b*u.length:=Nat.le_trans (by omega) su
  have w:=Nat.le_of_mul_le_mul_left ord q
  have fl:2≤F.length:=by
    apply Classical.byContradiction
    intro k'
    have z:=Nat.mul_le_mul_left b (show F.length≤1 by omega)
    have v:=Nat.le_self_pow (show 2≠0 by decide) u.length
    have z':u.length^2≤b*F.length:=du
    rw [Nat.mul_one] at z
    omega
  have gf:Redraw F W U₁ U₂ ν:=fun e he=>g e (fe.subset he)
  obtain ⟨a,e⟩:=f (by omega) ru ju du fl gf l
  obtain ⟨a',b',c',z⟩:=scaled ju ru gf l e (by omega)
  refine ⟨a',b',c',?_⟩
  have c:u.length≤count σ (still (residual a' b' c' X Y U₁ U₂)):=by
    apply List.Nodup.length_le_of_subset (r.gr.nv.sublist us)
    intro i hi
    exact List.mem_filter.mpr ⟨us.subset hi,_root_.decide_eq_true (residual_ok.mpr (z _ hi))⟩
  have y:=h (by omega) r j (travel r g a' b' c') (Nat.le_trans su (Nat.mul_le_mul_left b c))
  exact fun i hi=>residual_ok.mp (y _ hi)
end Parallel
end
end Aperture101.Motion

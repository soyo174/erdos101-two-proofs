import ApertureFoyerRaw101
/- Bounded oscillation on each row gives a bounded oscillation over the whole strong table, independent of its size. -/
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

theorem entry_count (r:Raw s t X Y W R) (j:Strong s t d₁) (n:2≤s.length)
    (a:p∈s) (P:V→Prop)
    (visit:∀e∈t,∀i k:Role,name i e=p→P (name k e)):
    s.length≤2*d₁*count s P:=by
  let rows:=Hol.select t (link (·=p))
  have u:=j (·=p)
  have z:=Abel.cntSplit s (·=p)
  rw [singlemem r.gr.nv a,Nat.one_mul] at u
  rw [singlemem r.gr.nv a] at z
  have v:s.length≤2*d₁*rows.length:=by
    rw [Nat.mul_assoc];unfold rows;change _≤2*(d₁*count _ _);omega
  let H:=Hol.select s P
  have pair (e:Quad V):∃q:V,e∈rows→q∈H ∧ attends e q ∧ q≠p:=by
    by_cases y:e∈rows
    · obtain ⟨m,i,k,g,h⟩:=select_in y
      exact ⟨_,fun _=>⟨Abel.selected.mpr ⟨(raw_chart r).1 _ m k,visit _ m _ k g⟩,
        Meridian.chosen k e,h⟩⟩
    exact ⟨p,fun h=>(y h).elim⟩
  have info (e:Quad V) (m:e∈rows):attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in m;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (m:e∈rows):= (pair e).choose_spec m
  refine Nat.le_trans v (Nat.mul_le_mul_left _ (Abel.charge (m:=H) (f:=f)
    (r.gr.nd.sublist List.filter_sublist) (fun _ h=>(y _ h).1) ?_))
  intro e he i hi eq
  have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
  exact Variation.two_labels r.gr r.sh r.gp (select_in he).1 (select_in hi).1 z₁
    (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2

def pace (C:K) : Nat→K
  | 0=>C
  | j+1=>pace C j+C

theorem pace_mono (u:0≤C) {i j:Nat} (h:i≤j):pace C i≤pace C j:=by
  induction j with
  | zero=>rw [show i=0 by omega];exact Std.le_refl _
  | succ j ih=>
    by_cases w:i=j+1
    · rw [w];exact Std.le_refl _
    have:=ih (by omega)
    rw [pace]
    grind

def spread_cap (d:Nat) (C:K):K:=pace C (Wave.budget d (2*d)+2)

theorem spread_all (r:Raw s t X Y W R) (j:Strong s t d₁) (n:2≤s.length)
    (c:0≤C) (a:p∈s) (b:q∈s)
    (z:∀e∈t,∀i k:Role,Box C (Z (name i e)-Z (name k e))):
    Box (spread_cap d₁ C) (Z q-Z p):=by
  let P:=fun k:Nat=>fun i=>Box (pace C k) (Z i-Z p)
  let M:=Wave.budget d₁ (2*d₁)+1
  have v:=entry_count r j n a (P 0) (by
    intro e m i k l
    simp only [P,pace,←l]
    exact z _ m _ _)
  have mono (i k:Nat) (l:i≤k) (v:V) (h:P i v):P k v:=by
    have:=pace_mono c l
    unfold P Box at *
    grind
  have add (i:Nat) (e:Quad V) (m:e∈t) (a b:Role) (h:P i (name a e)):P (i+1) (name b e):=by
    have:=z _ m b a
    unfold P Box at *
    rw [pace]
    grind
  have cost:Wave.budget d₁ (2*d₁)*count t (fun _=>False)<s.length^2:=by
    have v:0<s.length^2:=Nat.pow_pos (by omega)
    have z:t.filter (fun _=>false)=[]:=List.filter_eq_nil_iff.mpr (by simp)
    simp [Hol.count,z,v]
  have tail:=j.drift (sides r.gr).2.2 P _ cost v mono (fun i e m _=>add i e m)
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt tail
  apply entry_count r j n b
  intro e m i k y u
  have:=add M _ m k i u
  rw [y] at this
  exact no this

end Foyer
end
end Aperture101.Motion

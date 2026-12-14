import WaveSeed101
import WaveDrift101
import WavePulse101
namespace Array101.Wave
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)

def margin (R C:K):Nat→K
  | 0=>4*R+1
  | i+1=>margin R C i*C

theorem margin_hi (p:0≤R) (h:1≤C) (i:Nat): 1≤margin R C i:=by
  induction i with
  | zero=>rw [margin];grind
  | succ i ih=>
    rw [margin]
    have:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤margin R C i by grind)
    grind

theorem margin_inc (p:0≤R) (h:1≤C) {i j:Nat} (ij:i≤j):
    margin R C i≤margin R C j:=by
  induction j with
  | zero=>
    rw [show i=0 by omega]
    exact Std.le_refl _
  | succ j ih=>
    by_cases eq:i=j+1
    · rw [eq]
      exact Std.le_refl _
    have k:=ih (by omega)
    have m:=margin_hi p h j
    have:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤margin R C j by grind)
    rw [margin]
    grind

def Normed (s:List V) (t:List (Quad V)) (x:V→K) (B:Nat) (L:K):=
  ∀{z:V→K} {S T:Quad V→K},Lift t x z S T→∀p∈s,
    B*count s (fun q=>L*rad (z q)<rad (z p))<s.length

theorem force (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (hd:0<d) (bp:0<B) :
    ∃m:Nat,0<m ∧ ∃L:K,1≤L ∧ ∀{s:List V} {t:List (Quad V)}
      {x y:V→K} {w:Quad V→K×K},
      m≤s.length→Raw s t x y w R→Strong s t d→Normed s t x B L:=by
  have b:0<budget d B:=by unfold budget;repeat' first |apply Nat.mul_pos|omega
  obtain ⟨n,_,C,p,w⟩:=bundle law cg bar cp R _ Dial.roster rp b
  let M:=budget d B+1
  refine ⟨n+2,by omega,margin R C M,margin_hi rp p M,?_⟩
  intro s t x y Z size raw g z S T lift i hi
  let P:=fun j:Nat=>fun v=>rad (z i)≤margin R C j*rad (z v)
  have seed:s.length≤2*d*count s (P 0):=launch raw lift g hi (by omega)
  have cheap:=w (s:=s) (by omega) raw lift
  have rise (j l:Nat) (sub:j≤l) (v:V): P j v→P l v:=
    fun a=>Std.le_trans a (OrderedRing.mul_le_mul_of_nonneg_right
      (margin_inc rp p sub) (mag_nonneg _))
  have next (j:Nat) (e:Quad V) (_:e∈t) (ok:¬uneven z C Dial.roster e)
      (a b:Role) (h:P j (name a e)):P (j+1) (name b e):=by
    have u:rad (z (name a e))≤C*rad (z (name b e)):=
      Std.not_lt.mp (fun m=>ok ⟨b,Dial.all_names b,a,m⟩)
    have q:=margin_hi rp p j
    have r:=OrderedRing.mul_le_mul_of_nonneg_left u (show 0≤margin R C j by grind)
    unfold P at *
    rw [margin,Semiring.mul_assoc]
    exact Std.le_trans h r
  have v:=g.drift (sides raw.gr).2.2 P _ cheap seed rise next
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_sub _ (fun _ h=>Std.not_le.mpr h))) v

theorem Normed.control {L:K} (h:Normed s t x B L) (l:Lift t x z S T)
    (P:V→Prop) (mass:s.length≤B*count s P) (nz:0≤L)
    (ub:∀q∈s,P q→rad (z q)≤C): ∀p∈s,rad (z p)≤L*C:=by
  intro p hp
  apply Classical.byContradiction
  intro no
  refine Nat.not_lt_of_ge (Nat.le_trans mass (Nat.mul_le_mul_left _ ?_)) (h l _ hp)
  rw [count_total,count_total]
  apply total_mono
  intro i hi
  have w (u:P i):L*rad (z i)<rad (z p):=
    Std.lt_of_le_of_lt (OrderedRing.mul_le_mul_of_nonneg_left (ub _ hi u) nz) (Std.not_le.mp no)
  unfold yes;grind

end
end Array101.Wave
#print axioms Array101.Wave.force
#print axioms Array101.Wave.Normed.control

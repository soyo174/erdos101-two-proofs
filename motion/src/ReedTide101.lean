import ReedFence101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

def quota (d B P:Nat):=2*d*B*P
def slots:=box Dial.roster Dial.roster

theorem quota_pos (dp:0<d) (bp:0<B) (pp:0<P):0<quota d B P:=by
  unfold quota;repeat' first|apply Nat.mul_pos|omega

theorem flood (g:Strong s T d) (a:δ≤ε)
    (u:s.length≤B*count s (low U V₀ δ))
    (v:s.length≤P*count s (fun i=>¬low U V₀ δ i))
    (q:quota d B P*count T (fault U V₀ δ ε slots)<s.length^2):
    quota d B P*count T (full (low U V₀ δ))+s.length^2≤
    quota d B P*count T (full (low U V₀ ε)):=by
  have w:(count T (full (low U V₀ δ))+count T (link (low U V₀ δ)))≤
       count T (full (low U V₀ ε))+count T (fault U V₀ δ ε slots):=by
    apply Wave.worse (low_widen a)
    intro e _ m i j h
    exact Classical.byContradiction fun t=>m ⟨(i,j),
      mem_box.mpr ⟨Dial.all_names _,Dial.all_names _⟩,h,t⟩
  have t:=g (low U V₀ δ)
  have z:=Nat.mul_le_mul u v
  have k:=Nat.mul_le_mul_left (2*B*P) t
  have r:2*s.length^2≤quota d B P*count T (link (low U V₀ δ)):=by
    unfold quota;grind
  have y:=Nat.mul_le_mul_left (quota d B P) w
  rw [Nat.mul_add,Nat.mul_add] at y
  omega

theorem tide (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B P k:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B) (pp:0<P) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Arm s T x y U V₀ w S R→Strong s T d→
      s.length≤B*count s (low U V₀ δ)→s.length≤P*count s (fun i=>¬low U V₀ ε i)→
      k*s.length^2≤quota d B P*count T (full (low U V₀ ε)):=by
  induction k generalizing ε with
  | zero=>exact ⟨1,by omega,ε,ep,Std.le_refl _,by intros;simp⟩
  | succ k ih=>
    obtain ⟨N,q,η,v,z,f⟩:=fences law cg bar cp R d _ slots rp dp (quota_pos dp bp pp) ep
    obtain ⟨M,u,δ,t,h,j⟩:=ih v
    refine ⟨N+M,by omega,δ,t,Std.le_trans h z,?_⟩
    intro s T x y U V₀ w S n l g a b
    have b':s.length≤P*count s (fun i=>¬low U V₀ η i):=
      Nat.le_trans b (Nat.mul_le_mul_left _ (count_mono _ (fun i _ y x=>y (low_widen z i x))))
    have a':s.length≤B*count s (low U V₀ η):=
      Nat.le_trans a (Nat.mul_le_mul_left _ (count_mono _ (fun i _=>low_widen h i)))
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right (j (by omega) l g a b') _)
      (flood g z a' b' (f (by omega) l g))

theorem swell (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B P:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Arm s T x y U V₀ w S R→Strong s T d→
      s.length≤P*count s (fun i=>¬low U V₀ ε i)→
      B*count s (low U V₀ δ)<s.length:=by
  obtain ⟨N,np,δ,t,_,z⟩:=tide law cg bar cp R d B (P+1) (quota d B (P+1)+1) rp dp bp (by omega) ep
  refine ⟨N,np,δ,t,?_⟩
  intro s T x y U V₀ w S n l g b
  apply Nat.lt_of_not_ge
  intro a
  have v:=z n l g a (Nat.le_trans b (Nat.mul_le_mul_right _ (by omega)))
  have w:=Nat.le_trans v (Nat.mul_le_mul_left _
    (Nat.le_trans (Abel.cntCap _ _) (Hol.Physical.sides l.raw.gr).2.2))
  have :=Nat.pow_pos (n:=2) (Nat.lt_of_lt_of_le np n)
  rw [Nat.add_mul,Nat.one_mul] at w
  omega

end
end Array101.Reed
#print axioms Array101.Reed.swell
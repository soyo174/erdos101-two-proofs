import RippleGate101
namespace Array101.Ripple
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

open Array101.Reed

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

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

theorem wave (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B P k:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B) (pp:0<P) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ δ≤ε ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Flex s T x y U V₀ w S R δ→Strong s T d→
      s.length≤B*count s (low U V₀ δ)→s.length≤P*count s (fun i=>¬low U V₀ ε i)→
      k*s.length^2≤quota d B P*count T (full (low U V₀ ε)):=by
  induction k generalizing ε with
  | zero=>exact ⟨1,by omega,ε,ep,Std.le_refl _,by intros;simp⟩
  | succ k ih=>
    obtain ⟨N,q,η,v,z,f⟩:=gates law cg bar cp R d _ slots rp dp (quota_pos dp bp pp) ep
    obtain ⟨M,u,δ,t,h,j⟩:=ih v
    refine ⟨N+M,by omega,δ,t,Std.le_trans h z,?_⟩
    intro s T x y U V₀ w S n l g a b
    have b':s.length≤P*count s (fun i=>¬low U V₀ η i):=
      Nat.le_trans b (Nat.mul_le_mul_left _ (count_mono _ (fun i _ y x=>y (low_widen z i x))))
    have a':s.length≤B*count s (low U V₀ η):=
      Nat.le_trans a (Nat.mul_le_mul_left _ (count_mono _ (fun i _=>low_widen h i)))
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right (j (by omega) l g a b') _)
      (flood g z a' b' (f (by omega) (l.widen h) g))

theorem surge (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B P:Nat)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Flex s T x y U V₀ w S R δ→Strong s T d→
      s.length≤P*count s (fun i=>¬low U V₀ ε i)→
      B*count s (low U V₀ δ)<s.length:=by
  obtain ⟨N,np,δ,t,_,z⟩:=wave law cg bar cp R d B (P+1) (quota d B (P+1)+1) rp dp bp (by omega) ep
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

theorem raised {A:K} (q:Raw s T x y w R) (h:Height s T x y w)
    (c:Near T x U V₀ w S δ) (small:δ≤1) (p:1≤R) (a:1≤A) (b:∀i∈s,low U V₀ A i):
    Flex s T x y U V₀ w S (Reed.room R (A+1)) δ:=by
  have :=OrderedRing.mul_nonneg (show 0≤A by grind) (show 0≤R by grind)
  have r:R≤Reed.room R (A+1):=by unfold Reed.room;grind
  have v:A≤Reed.room R (A+1):=by unfold Reed.room;grind
  refine ⟨⟨q.gr,q.th,q.sh,q.gp,fun i m=>(q.bx _ m).widen r⟩,h,c,?_,?_,
    fun i m=>(b _ m).1.widen v⟩
  · intro e m
    have k:=slope q h m
    have z:=Meadow.seen q m .A
    have u:=diff ((rad_box _ _).mpr (h.small _ z)) (product k ((rad_box _ _).mpr (q.bx _ z)))
    rw [linked q m,show (w e).1*x (name .A e)+(w e).2-(w e).1*x (name .A e)=(w e).2 by grind] at u
    constructor <;> rw [←rad_box,Reed.room] <;> grind
  intro e m
  have z (i:Role):rad ((S e).1*x (name i e)+(S e).2)≤3*(A+1):=by
    have l:=c e m i
    obtain ⟨j,g⟩:=b _ (Meadow.seen q m i)
    have h₀:=diff ((rad_box _ _).mpr g) (product (slope q h m) ((rad_box _ _).mpr j))
    rw [rad_box] at h₀ ⊢;unfold Box at l h₀ ⊢;grind
  have k:=diff (z .A) (z .B)
  rw [show (S e).1*x (name .A e)+(S e).2-((S e).1*x (name .B e)+(S e).2)=
      (S e).1*(x (name .A e)-x (name .B e)) by grind,mag_mul] at k
  have l:=OrderedRing.mul_le_mul_of_nonneg_left (Wave.rad_delta q.gp (by simp:Role.A≠.B) m)
    (mag_nonneg (S e).1)
  rw [Semiring.mul_one] at l
  have u:=diff (z .A) (product (Std.le_trans l k)
    ((rad_box _ _).mpr (q.bx _ (Meadow.seen q m .A))))
  rw [show (S e).1*x (name .A e)+(S e).2-(S e).1*x (name .A e)=(S e).2 by grind] at u
  constructor <;> rw [←rad_box,Reed.room] <;> grind

theorem remove (q:Raw s T x y w R) (c:Near T x U V₀ w S δ) (M:Motor K):
    Near T x (short U x y M.X 1) (short V₀ x y M.Y 1) w (Reed.debit S w M 1) δ:=by
  intro e he i
  have a:=c e he i
  have b:=M.first (linked q he i)
  unfold short Reed.debit
  dsimp;unfold Box at a ⊢;grind


theorem transfer (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K) (bar:Hol.Physical.Barrier V K)
    (cp:Supremum K) (R:K) (d B H:Nat) (ε:K)
    (rp:1≤R) (dp:0<d) (bp:0<B) (ep:0<ε) (M:Motor K):
    ∃N:Nat,0<N ∧ ∃η:K,0<η ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Strong s T d→Height s T x y w→
      Near T x U V₀ w S η→(∀i∈s,Box 1 (U i)∧Box 1 (V₀ i))→
      Distant s x y U V₀ H ε→B*count s (fun p=>Box η (U p-M.X (x p) (y p))∧
        Box η (V₀ p-M.Y (x p) (y p)))<s.length:=by
  have ap:=brim_pos M rp
  have lp:1≤Reed.room R (brim M R+1):=by
    have:=OrderedRing.mul_nonneg (show 0≤brim M R by grind) (show 0≤R by grind)
    unfold Reed.room;grind
  obtain ⟨N,np,η,p,r⟩:=surge law cg bar cp _ d B H lp dp bp ep
  refine ⟨N,np,if η≤1 then η else 1,by split <;> grind,?_⟩
  intro s T x y U V₀ w S n q z h c b g
  have t (i:V) (m:i∈s):low (short U x y M.X 1) (short V₀ x y M.Y 1) (brim M R) i:=by
    obtain ⟨k,l⟩:=motorBound M rp (q.bx _ m) (h.small _ m)
    obtain ⟨a,d⟩:=b _ m
    simp only [low,short,Semiring.one_mul,←rad_box]
    exact ⟨diff ((rad_box _ _).mpr a) k,diff ((rad_box _ _).mpr d) l⟩
  have y₀:=raised q h (remove q c M) (by split <;> grind) rp ap t
  have r₀:=r n (y₀.widen (by split <;> grind)) z
    (by simpa only [short,low,Semiring.one_mul] using g M)
  have a₀:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B
    (count_mono _ (fun i _=>low_widen (show (if η≤1 then η else 1)≤η by split <;> grind) i))) r₀
  simpa only [low,short,Semiring.one_mul] using a₀

end
end Array101.Ripple
#print axioms Array101.Ripple.transfer
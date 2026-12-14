import LarkGrow101
namespace Array101.Lark
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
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
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}

theorem cascade (g:Strong s t d) (cap:t.length≤s.length^2) (p:Nat→V→Prop)
    (u:∀i:Nat,Wave.budget d B*count t (breach (p i) (p (i+1)))<s.length^2)
    (seed:s.length≤2*d*count s (p 0)) (mono:∀i j,i≤j→∀v,p i v→p j v):
    B*count s (fun v=>¬p (Wave.budget d B+1) v) < s.length:=by
  apply Nat.lt_of_not_ge
  intro bad'
  let M:=Wave.budget d B
  let F:=fun i=>count t (full (p i))
  have gain (i:Nat) (hi:i≤M) : M*F i+s.length^2≤M*F (i+1):=by
    let a:=count s (p i)
    let b:=count s (fun j=>¬p i j)
    let x:=count t (link (p i))
    have sa:s.length≤2*d*a:=Nat.le_trans seed
      (Nat.mul_le_mul_left _ (count_sub _ (mono _ _ (Nat.zero_le _))))
    have sb:s.length≤B*b:=Nat.le_trans bad' (Nat.mul_le_mul_left _
      (count_sub _ (fun _ h k=>h (mono _ _ (show i≤M+1 by omega) _ k))))
    have q:a*b≤d*x:=g _
    have z:=Nat.mul_le_mul sa sb
    have m:=Nat.mul_le_mul_left (2*d*B) q
    have r:2*s.length^2≤M*x:=by unfold M Wave.budget;grind
    let bad:=breach (p i) (p (i+1))
    have k:=Nat.mul_le_mul_left M (worse (t:=t) (bad:=bad) (mono i (i+1) (by omega))
      (fun _ _ h i j y=>Classical.byContradiction (fun b=>h ⟨i,j,y,b⟩)))
    rw [Nat.mul_add,Nat.mul_add] at k
    change M*F i+M*x≤M*F (i+1)+M*count t bad at k
    have c:M*count t bad<s.length^2:=u i
    omega
  have it (i:Nat) (hi:i≤M+1) : i*s.length^2≤M*F i:=by
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) _) (gain i (by omega))
  have w:=Nat.le_trans (it (M+1) (by omega))
    (Nat.mul_le_mul_left M (Nat.le_trans (Abel.cntCap _ _) cap))
  rw [Nat.add_mul,Nat.one_mul] at w
  have m:=u 0
  omega

def climb (f:Nat→Nat) (k:Nat):Nat→Nat
  | 0=>k
  | n+1=>f (climb f k n)

theorem climb_mono {f:Nat→Nat} (a:∀k,k≤f k) (k:Nat) {i j:Nat} (h:i≤j):
    climb f k i≤climb f k j:=by
  induction h with
  | refl=>exact Nat.le_refl _
  | step _ ih=>exact Nat.le_trans ih (a _)

theorem flood (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃m:Nat,∀k:Nat,∃q:Nat, k≤q ∧
    ∀{E:Type} {T:List E} {s:List V} {t:List (Quad V)} {X Y:E→V→K} {W:E→Quad V→K×K},
      ∀z∈T,m≤s.length→Gallery T s t X Y W R→Strong s t d→
      s.length≤B*count s (known T X Y k)→
      4*d*count s (fun v=>¬known T X Y q v) < s.length:=by
  let D:=d+B
  obtain ⟨m,h⟩:=local_rate law cg bar cp R (Wave.budget D (4*d)) rp (by
    unfold Wave.budget D;repeat' first|apply Nat.mul_pos|omega)
  refine ⟨m,?_⟩
  intro k
  let f:=fun i=>(h i).choose
  have a:∀i,i≤f i:=fun i=>(h i).choose_spec.1
  let U:=climb f k
  refine ⟨U (Wave.budget D (4*d)+1),climb_mono a k (Nat.zero_le _),?_⟩
  intro E T s t X Y W z hz big g c lo
  have cd:Strong s t D:=fun p=>Nat.le_trans (c p) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  let P:=fun i=>known T X Y (U i)
  refine cascade (B:=4*d) cd (sides (g _ hz).gr).2.2 P ?_ ?_ ?_
  · intro i
    exact (h (U i)).choose_spec.2 z hz big g
  · exact Nat.le_trans lo (Nat.mul_le_mul_right _ (show B≤2*D by unfold D;omega))
  exact fun i j q v p=>Nat.le_trans p (climb_mono a k q)

end
end Array101.Lark

#print axioms Array101.Lark.flood
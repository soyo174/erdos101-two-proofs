import WaveWall101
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

theorem tally {E:Type} (t:List E) (p q a b:E→Prop)
    (h:∀e∈t,p e→a e) (j:∀e∈t,q e→¬p e ∧ (a e ∨ b e)) :
    count t p+count t q≤count t a+count t b:=by
  simp only [count_total,←total_plus]
  refine total_mono _ ?_
  intro e he
  have:=h _ he
  have:=j _ he
  unfold yes
  grind

theorem worse {p q:V→Prop} {bad:Quad V→Prop}
    (mono:∀v,p v→q v)
    (push:∀e∈t,¬bad e→∀i j,p (name i e)→q (name j e)):
    count t (full p)+count t (link p)≤count t (full q)+count t bad:=by
  refine tally _ _ _ _ _ (fun _ _ h i=>mono _ (h i)) ?_
  rintro e he ⟨i,j,hi,hj⟩
  refine ⟨fun w=>hj (w j),?_⟩
  by_cases b:bad e
  · exact .inr b
  exact .inl (fun j=>push _ he b i j hi)

theorem count_sub {E:Type} (t:List E) {p q:E→Prop} (h:∀e,p e→q e):
    count t p≤count t q:=by
  rw [count_total,count_total]
  refine total_mono _ ?_
  intro e _
  have:=h e
  unfold yes;grind

def budget (d B:Nat):=4*d*d*B

theorem Strong.drift (g:Strong s t d) (cap:t.length≤s.length^2) (p:Nat→V→Prop)
    (bad:Quad V→Prop) (u:budget d B*count t bad<s.length^2)
    (seed:s.length≤2*d*count s (p 0)) (mono:∀i j,i≤j→∀v,p i v→p j v)
    (push:∀i,∀e∈t,¬bad e→∀a b,p i (name a e)→p (i+1) (name b e)):
    B*count s (fun v=>¬p (budget d B+1) v) < s.length:=by
  apply Nat.lt_of_not_ge
  intro bad'
  let M:=budget d B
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
    have r:2*s.length^2≤M*x:=by unfold M budget;grind
    have k:=Nat.mul_le_mul_left M (worse (t:=t) (mono i (i+1) (by omega)) (push i))
    rw [Nat.mul_add,Nat.mul_add] at k
    change M*F i+M*x≤M*F (i+1)+M*count t bad at k
    change M*count t bad<s.length^2 at u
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
  omega

end
end Array101.Wave

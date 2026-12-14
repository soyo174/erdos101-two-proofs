import BandScale101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


variable {F G : List H} {w : H → Nat}

theorem sponsors (mp : 0<m) (np : 0<n) (kp : 0<k)
    (card : F.length≤k*m) (all : n≤d*total F w)
    (each : ∀f∈F,m*w f≤d*n) :
    ∃G : List H,G.Sublist F ∧ m≤2*d*d*G.length ∧ ∀f∈G,n≤2*k*d*(m*w f) := by
  let q := fun f => n≤2*k*d*(m*w f)
  let G := Hol.select F q
  let L := Hol.select F (fun f => ¬q f)
  have miss : 2*k*d*(m*total L w) ≤ k*m*n := by
    rw [←total_const,←total_const]
    refine Nat.le_trans (total_le L _ n ?_) (Nat.mul_le_mul_right _ (Nat.le_trans
      List.filter_sublist.length_le card))
    intro f hf
    exact Nat.le_of_lt (Nat.lt_of_not_ge (select_in hf).2)
  have join : total G w+total L w=total F w := Abel.sumPart F q w
  have large : n≤2*d*total G w := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos kp mp)
    rw [←join] at all
    have h := Nat.mul_le_mul_left (2*k*m) all
    have j : 2*(k*m*n)≤k*m*(2*d*total G w)+2*k*d*(m*total L w) := by
      exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h (Nat.le_of_eq (by grind)))
    omega
  have side : m*total G w≤G.length*(d*n) := by
    rw [←total_const]
    exact total_le G _ _ (fun f hf => each f (select_in hf).1)
  refine ⟨G,List.filter_sublist,?_,fun _ h => (select_in h).2⟩
  apply Nat.le_of_mul_le_mul_right _ np
  refine Nat.le_trans (Nat.mul_le_mul_left m large) ?_
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ side) (Nat.le_of_eq (by grind))

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {U W : List K} {fs : List (Map K)} {wt : Map K → Nat}

theorem weighted (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (d : Nat) (dp : 0<d) :
    ∃J:Nat, 0<J ∧ ∀{m n:Nat}, J≤m → 0<n → ∀{U W : List K} {F : List (Map K)} {wt : Map K → Nat},
    U.Nodup → W.Nodup → F.Nodup → U.length≤m → W.length≤m →
    n≤d*total F wt → (∀f∈F,m*wt f≤d*n) → (∀f∈F,m≤d*hits U W f) →
    ∃Z : List (Map K),Z.Sublist F ∧ n≤J*total Z wt ∧ Pencil Z := by
  let k := denseCap d+1
  let g := 2*d*d+d
  obtain ⟨t,tp,rule⟩ := pencil_rich K g (by unfold g;omega)
  refine ⟨t+6*d+t*(2*k*d),by omega,?_⟩
  intro m n big np U W F wt nu nw nf ua wa size price rich
  have mp : 0<m := by omega
  have card : F.length≤k*m := Nat.le_trans (linear ua wa nu nf dp (by omega) rich)
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨G,o,l,many⟩ := sponsors mp np (by unfold k;omega : 0<k) card size price
  obtain ⟨Z,p,z,pen⟩ := rule (by omega : t≤m) nu nw (nf.sublist o) ua wa
    (Nat.le_trans l (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    (fun f h => Nat.le_trans (rich f (o.subset h)) (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  refine ⟨Z,p.trans o,?_,pen⟩
  have side : Z.length*n ≤ 2*k*d*(m*total Z wt) := by
    rw [←total_flat,←total_const,←total_const]
    exact total_mono Z (fun f h => many f (p.subset h))
  have bound := Nat.le_trans (Nat.mul_le_mul_right n z)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc t Z.length n)) (Nat.mul_le_mul_left _ side))
  have lim : n≤t*(2*k*d)*total Z wt := by
    apply Nat.le_of_mul_le_mul_left _ mp
    exact Nat.le_trans bound (Nat.le_of_eq (by grind))
  exact Nat.le_trans lim (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
end
end Array101.Band
#print axioms Array101.Band.weighted
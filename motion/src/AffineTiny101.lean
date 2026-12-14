import AffineExpand101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {X F Y Z P : List (Map K)}
  {p q a b : Map K} {r s n d k : Nat}

def clones (P : List (Map K)) (p : K×K) : Map K :=
  ⟨(lift P p.1).m,p.2,(lift P p.1).nz⟩

theorem tagged_copy {u v : K×K} (a : u∈box (L P) (T P 4)) (b : v∈box (L P) (T P 4))
    (eq : clones P u = clones P v) : u=v := by
  refine Prod.ext ?_ (congrArg Map.c eq)
  have h : (lift P u.1).m=(lift P v.1).m := by
    change (clones P u).m=(clones P v).m
    exact congrArg Map.m eq
  rwa [(rises (mem_box.mp a).1).2,(rises (mem_box.mp b).1).2] at h

theorem Core.priceL (h : Core P Y b n k) (nd : Y.Nodup) (sz : n ≤ d*Y.length) :
    (T P 10).length ≤ k^11*d*(T P 4).length := by
  have pushed : Y.length≤P.length :=
    charge (f:=fun y => y*b⁻¹) nd h.push (fun _ _ _ _ p => Map.cancel_right p)
  have z : 0<(L P).length := List.length_pos_of_mem (entered h.unit)
  apply Nat.le_of_mul_le_mul_left _ z
  exact Nat.le_trans h.expand (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_trans sz (Nat.mul_le_mul_left d
      (Nat.le_trans pushed h.count)))) (by grind))

def crowd (d : Nat) := denseCap d*d + 6*d

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Core.little (h : Core P Y b n k) (dp : 0<d)
    (sz : (T P 10).length≤d*(T P 4).length)
    (nz : ∃x∈T P 4,x≠0) : (L P).length ≤ crowd d := by
  let R := T P 4
  let S := T P 10
  have z : (0:K)∈R := shift_mem.mpr (by
    rw [show shift (0:K)=1 by rfl]
    exact unit_mem h.unit 4)
  by_cases w : 6≤R.length
  · let n := d*R.length
    let W := (box (L P) R).map (clones P)
    have wn : W.Nodup := cleanMap (cleanBox (clean _) (clean _)) (fun _ a _ b => tagged_copy a b)
    have small : R.length≤n := Nat.le_mul_of_pos_left _ dp
    have rich (g) (hg : g∈W) : n≤d*hits R S g := by
      apply Nat.mul_le_mul_left
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
      obtain ⟨a,b⟩ := mem_box.mp hp
      refine (show R.Nodup from clean _).length_le_of_subset
        (l₂:=Hol.select R (fun u => (clones P p).atX u ∈ S)) ?_
      intro x hx
      refine selected.mpr ⟨hx,?_⟩
      change (lift P p.1).m*x+p.2∈S
      rw [(rises a).2]
      exact h.add a hx b
    have scale := linear small sz (clean _) wn dp
      (by rw [Nat.mul_comm 6];exact Nat.mul_le_mul_left d w) rich
    rw [show W.length=(L P).length*R.length by simp [W], show n=d*R.length from rfl,
      ←Nat.mul_assoc] at scale
    have lt := Nat.le_of_mul_le_mul_right scale (by omega : 0<R.length)
    unfold crowd
    omega
  obtain ⟨x,hx,neq⟩ := nz
  have y : (L P).length ≤ S.length := by
    refine charge (f:=fun m => m*x+0) (clean _) (fun _ a => h.add a hx z) ?_
    intro u _ v _ eq
    grind
  exact Nat.le_trans y (Nat.le_trans sz (Nat.le_trans (Nat.mul_le_mul_left d (by omega : R.length≤6))
    (by unfold crowd;grind)))

end
end Array101.Affinity
#print axioms Array101.Affinity.Core.little

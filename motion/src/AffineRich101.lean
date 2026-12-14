import AffinePencil101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {X F Y Z P : List (Map K)}
  {p q a b : Map K} {r s n d k : Nat}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {U V : List K}

/-- Uniform positive-fraction pencil. The input lists are actual sets, not
multisets. There is no upper bound or separation hypothesis on F. -/
theorem pencil_rich (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (d : Nat) (dp : 0<d) :
    ∃J:Nat, 0<J ∧ ∀{n:Nat}, J≤n → ∀{U V : List K} {F : List (Map K)},
    U.Nodup → V.Nodup → F.Nodup → U.length≤n → V.length≤n →
    n≤d*F.length → (∀f∈F,n≤d*hits U V f) →
    ∃Z,Z.Sublist F ∧ n≤J*Z.length ∧ Pencil Z := by
  let k := quotientFee d+1
  let e := k*stripFee d
  let c := pencilFee (stripFee e) (lineFee e*k)
  refine ⟨1+6*lineFee d+c, by omega, ?_⟩
  intro n wide U V F nu nv nf un vn sz rich
  let G := F.take n
  have o : G.Sublist F := List.take_sublist _ _
  have gn : G.length ≤ n := by simp [G];omega
  have gsz : n≤d*G.length := by
    simp only [G,List.length_take]
    by_cases d' : n≤F.length
    · rw [Nat.min_eq_left d']
      exact Nat.le_mul_of_pos_left _ dp
    rw [Nat.min_eq_right (by omega)]
    exact sz
  obtain ⟨X,hx,size,small⟩ := strong_subset nu nv (nf.sublist o) dp un vn gn
    (by omega) gsz (fun f hf => rich f (o.subset hf))
  have bound : (quot X).length ≤ k*n := Nat.le_trans small (Nat.mul_le_mul_right _ (by unfold k;omega))
  obtain ⟨P,Y,b,hy,z,h⟩ := central ((nf.sublist o).sublist hx)
    (Nat.le_trans hx.length_le gn) size (by omega) (Nat.succ_pos _) bound
  have yr := hy.trans (hx.trans o)
  obtain ⟨Z,hz,p,pen⟩ := h.pencil (nf.sublist yr) (by omega) z
  exact ⟨Z,hz.trans yr,Nat.le_trans p (Nat.mul_le_mul_right _ (by change c≤_;omega)),pen⟩
end
end Array101.Affinity
#print axioms Array101.Affinity.pencil_rich
import PalmProduce101
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian
open CapVal101 CapViewAD101 Array101.Hol
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V E K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s : List V} {t : List E} {r:Row V E} {x y : V → K} {z : E → K×K}
  {X Y : Nat→V→K} {W : Nat→E→K×K} {R : K} {N D I J : Nat} {i j : Role}


def Crowded (V:Type) (R:K) (D:Nat) (i j:Role) :=
  ∀m:Nat,∀ε:K,0<ε→∃d:Snapshot V K,Raw d.s d.t d.x d.y d.z R ∧ Cluster i j d.t d.x ε ∧
    m≤d.s.length ∧ d.s.length^2 ≤ D*d.t.length

structure Grid (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (R:K) (i j:Role) (D I:Nat) : Prop where
  physical : ∃a b Z,Raw s t a b Z R
  density : s.length^2≤D*t.length
  pair : FixedPair i j t x
  gap : Gap dots t x
  rows : ∀e∈t,∀v,Hit dots e v→On x y (w e) v
  small : ∀p,I*(block t w p).length ≤ t.length

omit [OrderedRing K] in
theorem flattened (r:target A dots (remain (V:=V) R i j) J (1*I) D (J*N)) :
    ∃s:List V,∃t x y w,N<t.length ∧ Grid s t x y w R i j ((4*D+2)*J) I := by
  rw [Nat.one_mul] at r
  obtain ⟨t,x,y,X,Y,Z,w,b,k,sn,⟨u,s₀,a₀,b₀,w₀,live⟩,big,cap,_⟩:=r
  let T:=(board dots t w).value
  let test:=fun p=>J*I*parts t w p<T
  let f:=Array101.Hol.select t (fun e=>test (w e))
  have subf:f.Sublist t:=List.filter_sublist
  have many:T<J*f.length:=Nat.lt_of_lt_of_le sn.extra
    (Nat.mul_le_mul_left _ (Nat.le_trans (total_mono _ (by
      intro i _
      split <;> split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | contradiction))
      (booked_le (sites_stable t w) t w test)))
  have pos:=Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) many)
  have ac := capacity sn.geometry.nd sn.geometry.ac
  have bd := capacity sn.geometry.nd sn.geometry.bd
  have low : t.length ≤ T := by
    simp only [T,Partition.value,board,ledger]; omega
  have enough := Nat.lt_of_mul_lt_mul_left (Nat.lt_trans (Nat.lt_of_lt_of_le big low) many)
  obtain ⟨s,_,m,c⟩:=live.compress
  refine ⟨s,f,x,y,w,enough,⟨a₀,b₀,w₀,m.restrict subf⟩,?_,
    fun _ e _ p=>u _ (subf.subset e) _ (subf.subset p),
    (sn.sample.restrict subf).gap,fun _ he=>sn.geometry.live _ (subf.subset he),?_⟩
  · have wt:s.length^2 ≤ (4*D+2)*T := Nat.le_trans (Nat.pow_le_pow_left c 2)
      (square_roles (by omega : 0<t.length) ac bd cap)
    rw [Nat.mul_assoc]
    exact Nat.le_trans wt (Nat.mul_le_mul_left _ (Nat.le_of_lt many))
  intro a
  by_cases ne : block f w a = []
  · rw [ne];simp
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨inF,atA⟩ := select_in he
  have cheap := (select_in inF).2
  rw [atA] at cheap
  have suba : (block f w a).Sublist (block t w a) := subf.filter _
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans suba.length_le (sn.geometry.slot_bound a)))
    (Nat.le_of_lt (Nat.lt_trans cheap many))



end
end Array101.OrderCut
#print axioms Array101.OrderCut.flattened

namespace Array101.OrderCut
theorem bank_small {V E : Type} {t : List E} {a : E → V} {s : List V}
    (h : ∀e∈t,a e∈s) : (bank t a).length ≤ s.length := by
  apply (nodup _ _).length_le_of_subset
  intro i z
  obtain ⟨e,he,rfl⟩ := bank_in.mp z
  exact h e he
end Array101.OrderCut

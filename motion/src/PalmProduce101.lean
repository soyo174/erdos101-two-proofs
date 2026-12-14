import PalmScene101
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


structure Shard (A:Ultra) (r:Row V E) (t:List E) (x y:V→K) (X Y:Nat→V→K)
    (W:Nat→E→K×K) (z:E→K×K) (p:E) (k:Nat→K) (J I:Nat) : Prop extends Scene A r t x y X Y W z p k where
  extra : (board r t z).value < J*(board r t z).scraps (J*I)

def target (A:Ultra) (r:Row V E) (R:Trait V E K) (J I D N:Nat) :=
  let _ := (inferInstance : Std.IsLinearOrder K)
  let _ := (inferInstance : Std.LawfulOrderLT K)
  ∃t x y X Y W z p k,Shard A r t x y X Y W z p k J I ∧ R t x X Y W ∧
    N<t.length ∧ (board r t z).value ≤ D*t.length ∧
    (board r t z).value < J*total (sites t z) (fun i=>
      if I*parts t z i<(board r t z).value then (block t z i).length else 0)

theorem scraps_down {H:Type} (p:Partition V H) (g:I≤J) : p.scraps J≤p.scraps I:=by
  refine total_mono _ fun q _=>?_
  by_cases k:J*p.w q<p.value
  · rw [if_pos k,if_pos (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ g) k)]
    exact Nat.le_refl _
  rw [if_neg k]
  exact Nat.zero_le _

theorem harvest {R:Trait V E K} (cp:Supremum K) (cl:ClosedTrait R) (big:Partition.Big (supply A r R) D) :
    ∃J,0<J ∧ ∀I N:Nat,0<I→target A r R J I (6*D) N:=by
  obtain ⟨q,hq,b⟩:=big.choose
  refine ⟨2*q,by omega,?_⟩
  intro I N _
  obtain ⟨n,a,b,c,d,l,⟨⟨t,x,X,Y,W,g,h,eA,eB,eC,eD,rfl⟩,_,bd,_⟩,f⟩:=b (I+2*q*I) (N+1)
  obtain ⟨y,z,p,k,u⟩:=g.scene cp (by omega)
  have pay: (board r t z).Legal (supply A r R) t.length:=by
    refine u.geometry.legal ⟨_,_,_,_,_,g,h,rfl,rfl,rfl,rfl,rfl⟩ ?_
    intro i _
    exact ⟨_,_,_,_,_,g.restrict sub,cl _ _ _ _ _ h _ sub,rfl,rfl,rfl,rfl,rfl⟩
  have hot:=f (board r t z) eA eB eC eD pay u.geometry.covers_mass
  refine ⟨t,x,y,X,Y,W,z,p,k,⟨u,Nat.lt_of_lt_of_le hot
    (Nat.mul_le_mul_left _ (scraps_down _ (Nat.le_add_left _ _)))⟩,h,by omega,?_,?_⟩
  · subst a b c d
    rw [Nat.mul_assoc] at bd ⊢
    exact Nat.le_trans bd (Nat.mul_le_mul_right _ (by decide))
  exact Nat.lt_of_lt_of_le hot (Nat.mul_le_mul_left _ (scraps_down _ (Nat.le_add_right _ _)))


end
end Array101.OrderCut
#print axioms Array101.OrderCut.harvest

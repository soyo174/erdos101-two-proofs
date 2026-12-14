import PipitDouble101
namespace Array101.Pipit
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v : K}
  {l l' : List K}

open Aperture101.Motion.Pendulum
variable {P Q H D:Pen K} {X Y:Role→K} {m n k:Nat} {i j o:Role}


theorem Board.spout (h:Board D F X Y n s t) (i:Role) (nn:k≤n)
    (r:∀m,m≤k→Rise D F (X i) (Y i) m):
    Spout D F s (X i) (Y i) k:=by
  intro m e
  obtain ⟨Q,b,c⟩:=h.move (Nat.le_trans e nn) (r m e)
  have ux:∀j,j<m→Q (power D (X i) j)=0:=fun _ d=>b (Gen.has _ (inX _ _ _ d))
  have uy:∀j,j<m→Q (power D (Y i) j)=0:=fun _ d=>b (Gen.has _ (inY _ _ _ d))
  refine ⟨Q,b.nest (Gen.sub _ _),?_,?_⟩
  · intro j u
    have x:iter D Q j (X i)=0:=iter_nul (fun _ a=>ux _ (Nat.lt_of_le_of_lt a u))
    have y:iter D Q j (Y i)=0:=iter_nul (fun _ a=>uy _ (Nat.lt_of_le_of_lt a u))
    unfold normal
    rw [x,y];grind
  unfold normal
  rw [first ux,first uy];grind

theorem spare (i j:Role):∃o:Role,i≠o ∧ j≠o:=by
  by_cases a:i≠.A ∧ j≠.A
  · exact ⟨_,a⟩
  by_cases b:i≠.B ∧ j≠.B
  · exact ⟨_,b⟩
  exact ⟨.C,by grind⟩

theorem Board.onward (h:Board D F X Y n s t) (nn:k≤n)
    (r:Spout D F s (X i) (Y i) k) (j:Role):
    Spout D F s (X j) (Y j) k:=by
  obtain ⟨o,u,v⟩:=spare i j
  have nz:Pendulum.ratio X i j o≠0:=by
    have c:=h.diff _ _ u
    have q:=h.diff _ _ v
    have z:=Field.mul_inv_cancel (show X i-X o≠0 by grind)
    unfold Pendulum.ratio
    grind
  intro m e
  obtain ⟨P,b,q,f⟩:=r m e
  obtain ⟨Q,d,p⟩:=send h.relay h.col h.diff i j o u b
  refine ⟨Q,d,?_,?_⟩
  · intro l z
    rw [p _ (by omega),q l z];grind
  rw [p _ (by omega)];grind

theorem Board.freezes (h:Board D F X Y n s t) (u:¬Rise D F (X i) (Y i) k):
    D.stable (Arena F (steps D (X i) (Y i) k)) ∧
    Arena F (steps D (X i) (Y i) k) (X i) ∧ Arena F (steps D (X i) (Y i) k) (Y i):=by
  have p:=Classical.byContradiction u
  constructor
  · apply Pen.carry (fun _ g=>Arena.sub _ _ (h.stable g))
    intro z z₀
    rcases List.mem_append.mp z₀ with a|b
    · obtain ⟨j,e,rfl⟩:=List.mem_map.mp a
      have c:=List.mem_range.mp e
      rw [power_next]
      by_cases r:j+1=k
      · rw [r];exact Know.of_dep h.ch (Gen.base _ _) p.1
      exact Arena.has _ (inX _ _ _ (by omega))
    obtain ⟨j,e,rfl⟩:=List.mem_map.mp b
    have c:=List.mem_range.mp e
    rw [power_next]
    by_cases r:j+1=k
    · rw [r];exact Know.of_dep h.ch (Gen.base _ _) p.2
    exact Arena.has _ (inY _ _ _ (by omega))
  cases k with
  | zero=>exact ⟨Know.of_dep h.ch (Gen.base _ _) p.1,Know.of_dep h.ch (Gen.base _ _) p.2⟩
  | succ j=>exact ⟨Arena.has _ (inX _ _ _ (Nat.succ_pos j)),Arena.has _ (inY _ _ _ (Nat.succ_pos j))⟩

theorem Board.stop (h:Board D F X Y n s t) (nn:2*k≤n)
    (u:¬Rise D F (X i) (Y i) k) (j:Role):
    ∃m:Nat,m≤2*k ∧ ¬Rise D F (X j) (Y j) m:=by
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,a,b⟩:=h.freezes u
  have q:=h.spout j nn (fun m e=>Classical.byContradiction (fun d=>bad ⟨m,e,d⟩))
  have p:=h.onward nn q i
  have o:=Pendulum.rank (l:=steps D (X i) (Y i) k) h.ch p (fun r _=>
    ⟨Know.dep h.ch (Gen.base _ _) (iter_inside v a r),
     Know.dep h.ch (Gen.base _ _) (iter_inside v b r)⟩)
  simp only [steps,List.length_append,List.length_map,List.length_range] at o
  omega


theorem Board.finite (h:Board D F X Y n s t) (nn:2*k≤n)
    (u:¬Rise D F (X i) (Y i) k) (j:Role):
    ∃m:Nat,m≤2*k ∧ D.stable (Arena F (steps D (X j) (Y j) m)) ∧
      ∀r:Nat,Dep (Gen F (steps D (X j) (Y j) m)) (power D (X j) r) ∧
         Dep (Gen F (steps D (X j) (Y j) m)) (power D (Y j) r):=by
  obtain ⟨m,v,a⟩:=h.stop nn u j
  obtain ⟨z,p,q⟩:=h.freezes a
  exact ⟨m,v,z,fun r=>⟨Know.dep h.ch (Gen.base _ _) (iter_inside z p r),
     Know.dep h.ch (Gen.base _ _) (iter_inside z q r)⟩⟩

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.finite
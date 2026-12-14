import BandLines101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


variable [Field K] {F : V → Map K} {R : Nat}
theorem Scale.close (z : Scale s t a b c u v d m R) (h : Rides t a b c u v F)
    (np : 0<s.length) :
    ∃L : List E,L.Sublist t ∧ s.length*s.length≤d*(m*m)*L.length ∧ Single L c F := by
  let A := cols t a u
  let B := cols t b v
  let test := fun (p : K×K) (e : E) => u (a e)=p.1 ∧ v (b e)=p.2
  have cover (e) (he : e∈t) (_ : True) : ∃p∈Abel.box A B,test p e :=
    ⟨(u (a e),v (b e)),Abel.mem_box.mpr ⟨owns he (fun e => u (a e)),owns he (fun e => v (b e))⟩,rfl,rfl⟩
  have len : count t (fun _ => True)=t.length := by simp [count]
  have tp : 0<t.length := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos np np) z.dense)
  obtain ⟨p,_,r⟩ := Abel.witness (Q:=test) cover (by rwa [len])
  rw [len,Abel.box_length] at r
  refine ⟨Hol.select t (test p),List.filter_sublist,?_,Or.inr ⟨p.1,p.2,?_⟩⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_trans z.dense (Nat.mul_le_mul_left _ (Nat.le_trans r
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul z.wa z.wb))))
  intro e he
  obtain ⟨et,eu,ev⟩ := select_in he
  rw [←eu,←ev]; exact h e et

theorem squeeze (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (d : Nat) (dp : 0<d) :
    ∃J:Nat, 0<J ∧ ∀{V E:Type} {s : List V} {t : List E} {a b c : E → V} {u v : V → K}
      {F : V → Map K}, 0<s.length → s.length*s.length≤d*t.length →
      Sides s t a b c u v → Rides t a b c u v F →
      ∃L : List E,L.Sublist t ∧ s.length*s.length≤J*L.length ∧ Single L c F := by
  let g := scaleFee d
  let e := 2*g*g + 2*g + g + 1
  obtain ⟨j,jp,guide⟩ := weighted K e (by unfold e;omega)
  refine ⟨j+g*(j*j),by omega,?_⟩
  intro V E s t a b c u v F np size z h
  obtain ⟨l,o,m,r,sc⟩ := z.scale size np dp
  have run : Rides l a b c u v F := fun _ a => h _ (o.subset a)
  by_cases small : m≤j
  · obtain ⟨L,y,lw,w⟩ := sc.close run np
    refine ⟨_,y.trans o,Nat.le_trans lw (Nat.mul_le_mul_right _ ?_),w⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul small small)) (Nat.le_add_left ..)
  let T := school l c s.length (2*g)
  have st : T.Sublist l := List.filter_sublist
  let p := fun f => F (c f)
  let wt := fun q => (block T p q).length
  have ns : s.length*s.length≤e*total (bank T p) wt := by
    unfold wt
    rw [bills]
    exact Nat.le_trans (scholar sc.atC sc.dense)
      (Nat.mul_le_mul_right _ (show 2*g≤e by unfold e;omega))
  have ed : g≤e := by unfold e;omega
  have rich : 2*g*g≤e := by unfold e;omega
  obtain ⟨Z,inc,profit,pen⟩ := guide (by omega : j≤m) (Nat.mul_pos np np)
    (OrderCut.nodup _ _) (OrderCut.nodup _ _) (OrderCut.nodup _ _) sc.wa sc.wb ns
    (fun f _ => Nat.le_trans (sc.fair run st f) (Nat.mul_le_mul_right _ ed))
    (fun f q => Nat.le_trans (sc.earns run np f q) (Nat.mul_le_mul_right _ rich))
  obtain ⟨L,lsub,lw,w⟩ := gather ((OrderCut.nodup _ _).sublist inc) pen T c F
  exact ⟨_,lsub.trans (st.trans o),Nat.le_trans profit
    (Nat.mul_le_mul (Nat.le_add_right ..) lw),w⟩

end
end Array101.Band
#print axioms Array101.Band.squeeze
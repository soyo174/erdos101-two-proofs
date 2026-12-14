import RillCatch101
namespace Array101.Rill
open Array101.Rail Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S P F L:List (K×K)} {p q z:K×K} {b n d H M k m w r R A B:Nat}
  {W Q:K×K→Nat}
variable {E: Type} {t l:List E} {a b c w:E→K×K} {T:List K} {u v:K} {i j e:E}

def tick (T:List K) (u:K) := count T (fun v=>v<u)
def zone (T:List K) (k:Nat) (u:K) := tick T u / k

theorem tick_lt (h:u∈T) (j:u<v):tick T u<tick T v:=by
  have pos:0<count T (fun w=>w=u):=List.length_pos_of_mem (selected.mpr ⟨h,rfl⟩)
  have low:tick T u+count T (fun w=>w=u)≤tick T v:=by
    unfold tick
    rw [count_total,count_total,count_total,←total_plus]
    refine total_mono _ ?_
    intro i _
    unfold yes
    split <;> split <;> split <;> grind
  omega

omit [Field K] [OrderedRing K] in
theorem zone_mono (T:List K) (k:Nat) (g:u≤v):zone T k u≤zone T k v:=
  Nat.div_le_div_right (count_mono _ (fun _ _ h=>Std.lt_of_lt_of_le h g))

theorem zone_size (kp:0<k) (r:T.Nodup) (m:Nat): (block T (zone T k) m).length≤k:=by
  refine Nat.le_trans ?_ (show (List.range k).length≤k by simp)
  refine Abel.charge (f:=fun s=>tick T s % k) (r.sublist sub)
    (fun _ _=>List.mem_range.mpr (Nat.mod_lt _ kp)) ?_
  intro u hu v hv h
  obtain ⟨l,c⟩:=select_in hu
  obtain ⟨j,g⟩:=select_in hv
  have p:tick T u=tick T v:=by
    rw [←Nat.mod_add_div (tick T u) k,←Nat.mod_add_div (tick T v) k,h]
    rw [show tick T u/k=tick T v/k from c.trans g.symm]
  have q:=tick_lt (v:=v) l
  have r:=tick_lt (v:=u) j
  grind

def joint (p q:K×K) := (p.2-q.2)*(p.1-q.1)⁻¹
def risk (T:List K) (k:Nat) (u:K) (p q:K×K) := p≠q ∧ zone T k (joint p q)=zone T k u

theorem bracket (d:p≠q) (g:ht p u≤ht q u) (h:ht q v≤ht p v) :
    u≤joint p q ∧ joint p q≤v ∨ v≤joint p q ∧ joint p q≤u := by
  unfold ht at g h
  have m:p.1-q.1≠0:=by
    intro z
    have a:p.1=q.1:=by grind
    rw [a] at g h
    exact d (Prod.ext a (by grind))
  have e:joint p q*(p.1-q.1)=p.2-q.2:=by
    have:=Field.inv_mul_cancel m
    unfold joint
    grind
  have y:joint p q*(p.1-q.1)≤u*(p.1-q.1):=by rw [e];grind
  have z:v*(p.1-q.1)≤joint p q*(p.1-q.1):=by rw [e];grind
  by_cases b:0<p.1-q.1
  · right
    constructor
    · exact byContradiction fun h=>Std.not_le.mpr (OrderedRing.mul_lt_mul_of_pos_right (Std.not_le.mp h) b) z
    exact byContradiction fun h=>Std.not_le.mpr (OrderedRing.mul_lt_mul_of_pos_right (Std.not_le.mp h) b) y
  have b':p.1-q.1<0:=by grind
  left
  constructor
  · exact byContradiction fun h=>Std.not_le.mpr (OrderedRing.mul_lt_mul_of_neg_right (Std.not_le.mp h) b') y
  exact byContradiction fun h=>Std.not_le.mpr (OrderedRing.mul_lt_mul_of_neg_right (Std.not_le.mp h) b') z

theorem alerts (d:p≠q) (g:ht p u≤ht q u) (h:ht q v≤ht p v)
    (c:zone T k u=zone T k v) : risk T k u p q := by
  refine ⟨d,?_⟩
  rcases bracket d g h with ⟨a,b⟩|⟨a,b⟩
  · have:=zone_mono T k a
    have:=zone_mono T k b
    omega
  have:=zone_mono T k a
  have:=zone_mono T k b
  omega

end
end Array101.Rill
#print axioms Array101.Rill.alerts
#print axioms Array101.Rill.zone_size

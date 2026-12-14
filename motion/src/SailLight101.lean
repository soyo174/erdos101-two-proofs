import SailPlot101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

def quiet (t:List E) (w:E→K×K) (N n:Nat) :=
  ∀v,N^2*(block t w v).length ≤ n^2

theorem Tower.bill (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w) (p:K×K) :
    (block t w p).length ≤ (Rail.visits (lines t a b x y) p * (d*h))^2 := by
  let l := block t w p
  let F := Hol.select (lines t a b x y) (Rail.passes p)
  have subl : l.Sublist t := OrderCut.sub
  have y0 := z.frame.cut subl
  have a1 : (bank l a).length ≤ F.length*h := by
    refine size_by_colour y0.ka (z.heights.one.cut subl) ?_
    intro e he
    obtain ⟨i,r⟩ := select_in he
    exact selected.mpr ⟨Abel.mem_tidy.mpr (List.mem_append_left _
      (owns i (fun e=>sky x y (a e)))),r ▸ g.one _ i⟩
  have b1 : (bank l b).length ≤ F.length*h := by
    refine size_by_colour y0.kb (z.heights.two.cut subl) ?_
    intro e he
    obtain ⟨i,r⟩ := select_in he
    exact selected.mpr ⟨Abel.mem_tidy.mpr (List.mem_append_right _
      (owns i (fun e=>sky x y (b e)))),r ▸ g.two _ i⟩
  have u := Nat.mul_le_mul_left F.length (Nat.le_mul_of_pos_left h z.dp)
  rw [Nat.pow_two]
  exact Nat.le_trans (capacity y0.nd y0.ab)
    (Nat.mul_le_mul (Nat.le_trans a1 u) (Nat.le_trans b1 u))

def ceiling (d:Nat) := 2*d*(216*(2*d*d)^2)
theorem bound_pos (dp:0<d) : 0<ceiling d :=
  Nat.mul_pos (Nat.mul_pos (by decide) dp)
   (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) dp) dp)))
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tower.light (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w)
    (q:quiet t w (ceiling d) s.length) :
    ∃l : List E,l.Sublist t ∧ s.length^2≤2*d*l.length ∧
      ∀e∈l,Rail.visits (lines t a b x y) (w e)<6*ceiling d := by
  let F := lines t a b x y
  let B := ceiling d
  let good := fun e => Rail.visits F (w e)<6*B
  let H := Hol.select t (fun e => ¬good e)
  let P := bank H w
  let bill := fun v => (block t w v).length
  have nd:F.Nodup := Abel.clean _
  have subH:H.Sublist t := List.filter_sublist
  have pay : H.length ≤ total P bill := by
    rw [←bills H w]
    exact total_mono _ (fun _ _ => (subH.filter _).length_le)
  have hi : ∀p∈P,6*B≤Rail.visits F p := by
    intro v hv
    obtain ⟨e,m,rfl⟩ := bank_in.mp hv
    exact Nat.le_of_not_lt (select_in m).2
  have p := Rail.cheap bill (OrderCut.nodup H w) nd (bound_pos z.dp) hi
    (fun v _=>Nat.le_trans (q v) (Nat.pow_le_pow_left z.floor 2)) (fun v _=>z.bill g v)
  have v : F.length*(d*h)≤2*d*d*s.length := by
    have v := Nat.mul_le_mul_left d z.bound
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans v (Nat.le_of_eq ?_)) <;> grind
  have cover : B*H.length≤216*(2*d*d)^2*s.length^2 := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ pay) (Nat.le_trans p ?_)
    rw [Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
  have r : 2*d*H.length ≤ s.length^2 := by
    have ne := bound_pos z.dp
    unfold ceiling at ne
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_left ne)
    exact Nat.le_trans (Nat.le_of_eq (by unfold B ceiling;grind)) cover
  refine ⟨Hol.select t good,List.filter_sublist,?_,fun _ h=>(select_in h).2⟩
  have a : (Hol.select t good).length+H.length=t.length := cntSplit t good
  have v := z.den
  rw [←a,Nat.mul_add] at v
  rw [Nat.mul_assoc] at r ⊢
  omega

end
end Array101.Sail
#print axioms Array101.Sail.Tower.light
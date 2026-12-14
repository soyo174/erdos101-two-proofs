import RailChance101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge box cleanBox cntSplit selected box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {P F : List (K×K)} {E T : List (Edge K)}
  {e f g i : Edge K} {v w : K×K} {u s t : K} {a : Bool}

def pair (e:Edge K) := [e.l,e.r]
def four (p : Edge K×Edge K) := [p.1.l,p.1.r,p.2.l,p.2.r]

theorem sliver (nd : E.Nodup) (np:P.Nodup) (val : ∀g∈E,Valid P g) (sub : F.Sublist P) :
    count E (fun e => pair e⊆F) ≤ 3*count P (fun p => [p]⊆F) +
      count (clashes E) (fun i => four i⊆F) := by
  let T := Hol.select E (fun e => pair e⊆F)
  have mx (e : Edge K) (h : e∈T) : e∈E ∧ e.l∈F ∧ e.r∈F := by
    obtain ⟨k,i⟩ := select_in h
    exact ⟨k,i (by simp [pair]),i (by simp [pair])⟩
  have yes (e : Edge K) (h : e∈T) : Valid F e := by
    obtain ⟨k,i,j⟩ := mx e h
    have v := val _ k
    exact ⟨i,j,v.lt,v.start,v.stop,fun _ h => v.alone _ (sub.subset h)⟩
  have nt : T.Nodup := nd.filter _
  refine Nat.le_trans (linear nt yes) (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_)
  · refine (np.sublist sub).length_le_of_subset (l₂:=Hol.select P (fun p => [p]⊆F)) ?_
    intro p h
    exact selected.mpr ⟨sub.subset h,by simp [h]⟩
  have nx : (clashes T).Nodup := (cleanBox nt nt).filter _
  refine nx.length_le_of_subset (l₂:=Hol.select (clashes E) (fun i => four i⊆F)) ?_
  intro p h
  obtain ⟨b,c⟩ := select_in h
  obtain ⟨a,i,j⟩ := mx _ (mem_box.mp b).1
  obtain ⟨a',i',j'⟩ := mx _ (mem_box.mp b).2
  refine selected.mpr ⟨selected.mpr ⟨mem_box.mpr ⟨a,a'⟩,c⟩,?_⟩
  simp [four,i,j,i',j']

theorem crossing (np : P.Nodup) (nd : E.Nodup) (val : ∀g∈E,Valid P g)
    (b : Nat) : (b+1)^2*E.length ≤ 3*(b+1)^3*P.length + (clashes E).length := by
  let A := fun s => count E (fun e => pair e⊆s)
  let B := fun s => count P (fun p => [p]⊆s)
  let C := fun s => count (clashes E) (fun i => four i⊆s)
  have low : sumAt b P A≤sumAt b P (fun s => 3*B s+C s) :=
    sum_mono (fun _ sub => sliver nd np val sub) _
  rw [sum_plus _ _ (fun s => 3*B s) C,sum_scale] at low
  have ab : (b+1)^2*sumAt b P A=E.length*(b+1)^P.length := by
    refine expected np b 2 E pair ?_
    intro e he
    have v := val e he
    have z : e.l≠e.r := by have := v.lt; grind
    simp [pair,z,v.left,v.right]
  have bc : (b+1)^1*sumAt b P B=P.length*(b+1)^P.length := by
    exact expected np b 1 P (fun p => [p]) (by intro p h;simp [h])
  have cd : (b+1)^4*sumAt b P C=(clashes E).length*(b+1)^P.length := by
    refine expected np b 4 (clashes E) four ?_
    intro z hz
    obtain ⟨m,r⟩ := select_in hz
    have h := val _ (mem_box.mp m).1
    have i := val _ (mem_box.mp m).2
    obtain ⟨a,b,c,d⟩ := Cross.apart r h i
    have u : z.1.l ≠ z.1.r := by have := h.lt;grind
    have v : z.2.l ≠ z.2.r := by have := i.lt;grind
    simp [four,a,b,c,d,u,v,h.left,h.right,i.left,i.right]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<b+1) (n:=P.length))
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc _ P.length,←ab,←bc,←cd]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left ((b+1)^4) low)
    (Nat.le_of_eq ?_)) <;> grind

end
end Array101.Rail
#print axioms Array101.Rail.crossing
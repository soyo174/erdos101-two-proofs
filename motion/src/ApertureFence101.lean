import ApertureExile101
/- Adding arbitrary countable families of germ-sparse exceptional sets without changing the orbit budget. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

abbrev GermTest (V:Type) := (Nat→Quad V)→Prop

def Fence (A:Ultra) (R:Nat→Sheet V K B D) (L:GermTest V) :=
  ∀Q:Nat,0<Q→∃U:Nat→Quad V→Prop,
    A.p (fun n=>Q*(part (R n).W (U n)).length≤(R n).W.length) ∧
    ∀z,Active A R z→L z→A.p (fun n=>U n (z n))

variable {L G:GermTest V}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fence.mono (h:Fence A R L) (d:∀z,Active A R z→G z→L z) : Fence A R G := by
  intro q p
  obtain ⟨u,m,t⟩ := h q p
  exact ⟨u,m,fun z a g=>t z a (d z a g)⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fence.or (h:Fence A R L) (g:Fence A R G) :
    Fence A R (fun z=>L z ∨ G z) := by
  intro q p
  obtain ⟨u,m,t⟩ := h (2*q) (by omega)
  obtain ⟨v,b,s⟩ := g (2*q) (by omega)
  refine ⟨fun n e=>u n e ∨ v n e,A.more (A.both m b) ?_,?_⟩
  · rintro n ⟨t,s⟩
    have d := Nat.mul_le_mul_left (2*q) (Radar.count_union (q:=u n) (w:=v n)
      (p:=fun e=>u n e ∨ v n e) (R n).W (fun _ _ f=>f))
    rw [Nat.mul_add, Nat.mul_assoc] at d
    change q*(part (R n).W (fun e=>u n e ∨ v n e)).length≤_
    omega
  intro z a d
  rcases d with d|d
  · exact A.more (t z a d) (fun _ x=>.inl x)
  exact A.more (s z a d) (fun _ x=>.inr x)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fence.empty (A:Ultra) (R:Nat→Sheet V K B D) :
    Fence A R (fun _=>False) := by
  intro q _
  refine ⟨fun _ _=>False,A.all ?_,fun _ _ d=>False.elim d⟩
  intro n
  have eq : part (R n).W (fun _=>False)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi;exact (mem.mp hi).2
  rw [eq,List.length_nil,Nat.mul_zero]
  exact Nat.zero_le _

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fence.finite (l:List I) {U:I→GermTest V}
    (f:∀i∈l,Fence A R (U i)) :
    Fence A R (fun z=>∃i∈l,U i z) := by
  induction l with
  | nil=>simpa using empty A R
  | cons i l ih=>
    apply ((f i (by simp)).or (ih (fun j h=>f j (List.mem_cons_of_mem _ h)))).mono
    rintro z _ ⟨j,m,h⟩
    rcases List.mem_cons.mp m with rfl|b
    · exact .inl h
    exact .inr ⟨_,b,h⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem catalog (L:Nat→GermTest V) (h:∀k,Fence A R (L k)) (hp:0<p) :
    ∃T:Nat→Nat→Quad V→Prop,
      (∀j,A.p (fun n=>quota p j*(part (R n).W (T n j)).length≤(R n).W.length)) ∧
      ∀z,Active A R z→∀i j, i≤j→L i z→A.p (fun n=>T n j (z n)) := by
  have b := fun j=>Fence.finite (A:=A) (R:=R) (List.range (j+1)) (U:=L)
    (fun i _=>h i) (quota p j) (Nat.lt_of_lt_of_le (Nat.succ_pos j) (quota_large j hp))
  obtain ⟨t,g⟩ := Classical.axiomOfChoice b
  exact ⟨fun n j=>t j n,fun j=>(g j).1,fun z a i j d u=>
    (g j).2 z a ⟨i,List.mem_range.mpr (by omega),u⟩⟩


omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quota_twice (p j:Nat) : quota (2*p) j=2*quota p j := by
  simp only [quota,Nat.mul_assoc]
  rw [Nat.mul_left_comm 16 2]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem combine {U:Nat→Nat→Quad V→Prop}
    (b:∀j,A.p (fun n=>quota (2*p) j*(part (R n).W (T n j)).length≤(R n).W.length))
    (h:∀j,A.p (fun n=>quota (2*p) j*(part (R n).W (U n j)).length≤(R n).W.length))
    (j:Nat) :
    A.p (fun n=>quota p j*(part (R n).W (fun e=>T n j e ∨ U n j e)).length≤(R n).W.length) := by
  apply A.more (A.both (b j) (h j))
  rintro n ⟨f,g⟩
  have d := Nat.mul_le_mul_left (quota (2*p) j) (Radar.count_union (q:=T n j) (w:=U n j)
    (p:=fun e=>T n j e ∨ U n j e) (R n).W (fun _ _ v=>v))
  rw [Nat.mul_add] at d
  have b2 := Nat.le_trans d (Nat.add_le_add f g)
  rw [quota_twice,Nat.mul_assoc] at b2
  omega

end
end Aperture101.Meridian

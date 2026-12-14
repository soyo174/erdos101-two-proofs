import ApertureRadial101
/- A bounded seed budget supports an entire scale. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}
variable {W C : List V} {G J m k : Nat} {U : Nat → List (Quad V)}
open CapAD101 (mass tick mass_mono mass_const)

def tariff (B : Nat) := 4*B*B + (8*B*B*B*B+1)

theorem rations {B k : Nat} (pos : 0<B) (big : 4*B≤k) :
    ∃ h:Nat, 0<h ∧ B*k*(B*k*2) < tariff B*(h*h) ∧
      B*k*(h+2) ≤ 2*k*k ∧ h*(B*k)≤k*k := by
  let h := k/B
  have lo : h*B≤k := Nat.mul_le_of_le_div B h k (Nat.le_refl _)
  have hi : k < h*B+B := by
    have m := Nat.mod_add_div k B
    have o := Nat.mod_lt k pos
    rw [Nat.mul_comm B] at m
    unfold h;omega
  have hp : 0<h := by
    have q : h≠0 := by intro q;rw [q,Nat.zero_mul] at hi;omega
    exact Nat.pos_of_ne_zero q
  have hB : B≤h*B := Nat.le_mul_of_pos_left _ hp
  have t : k≤2*(h*B) := by omega
  refine ⟨h,hp,?_,?_,?_⟩
  · have w := Nat.mul_le_mul_left (2*B*B) (Nat.mul_le_mul t t)
    have q := Nat.mul_pos hp hp
    have n := Nat.mul_le_mul_right (h*h) (Nat.zero_le (4*B*B))
    unfold tariff;grind
  · have w := Nat.mul_le_mul_left k (show h*B+2*B ≤ 2*k by omega)
    grind
  · have w := Nat.mul_le_mul_right k lo
    grind

theorem by_rows (C : List V) (P : List (Quad V)) (charges : ∀i∈C,(pencil P i).length≤k) :
    (Net.part P (Hit C)).length ≤ C.length*k := by
  have m : mass P (fun e=>tick (Hit C e)) ≤ mass P (fun e=>mass C fun i=>tick (attends e i)) := by
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    unfold tick
    split
    · rename_i h;obtain ⟨i,hi,a⟩ := h
      exact List.length_pos_of_mem (Net.mem.mpr ⟨hi,a⟩ : i∈Net.part C (attends e))
    · omega
  rw [Harvest.mtick,Harvest.flip] at m
  refine Nat.le_trans m ?_
  rw [←mass_const]
  apply mass_mono
  intro i hi
  rw [Harvest.mtick];exact charges i hi

theorem reserve (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (sub : P⊆t) (nd : P.Nodup)
    (core : Core P C) (hit : ∀e∈P, Hit W e) (cn : C.Nodup)
    {B : Nat} (pos : 0<B) (kp : 0<k) (size : C.length≤B*k) (many : 8*k*k≤P.length) :
    ∃ l⊆C, l.length≤tariff B ∧ ∃T:List (Quad V), T.Sublist P ∧ 5*k*k≤T.length ∧
      ∀e∈T,∀i∈C, attends e i → i∈l ∨ Ready t (W++l) i := by
  by_cases big : 4*B≤k
  case neg =>
    have p := Nat.mul_le_mul_left B (Nat.le_of_not_ge big)
    have q := Nat.zero_le (8*B*B*B*B+1)
    refine ⟨C,List.Subset.refl _,by unfold tariff;grind,P,List.Sublist.refl _,?_,
      fun _ _ _ m _ => .inl m⟩
    have r := Nat.mul_le_mul_right k (Nat.mul_le_mul_right k (by decide : 5≤8))
    exact Nat.le_trans r many
  obtain ⟨h,hp,seed,low,high⟩ := rations pos big
  have cpos : 0<C.length := by
    have p := core.packed g sh sep sub nd
    have r := Nat.mul_pos (Nat.mul_pos (by decide : 0<8) kp) kp
    by_cases n : C.length=0
    · rw [n,Nat.zero_mul] at p;omega
    · omega
  let ripe : V→Prop := fun i=>h+2≤(pencil P i).length
  let L := Net.part C ripe
  let O := Net.part C fun i=>¬ripe i
  let R := spoke C W P
  have rich : ∀i∈L,h+2≤(Net.part C (R i)).length := by
    intro i m
    exact Nat.le_trans (Net.mem.mp m).2 (spoke_count g sh sep sub nd core hit i)
  have small : L.length≤B*k := Nat.le_trans (List.Sublist.length_le List.filter_sublist) size
  obtain ⟨l,subL,ld,price,ok⟩ := Harvest.choose cn rich hp hp cpos
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul size (Nat.mul_le_mul_right _ small)) seed)
  let F := Net.part L (Harvest.low R 2 l)
  have qO : (Net.part P (Hit O)).length ≤ 2*k*k := by
    have d : O.length≤B*k := Nat.le_trans (List.Sublist.length_le List.filter_sublist) size
    refine Nat.le_trans (by_rows O P ?_) (Nat.le_trans (Nat.mul_le_mul_right _ d) low)
    intro i m
    have n := (Net.mem.mp m).2
    unfold ripe at n
    omega
  have qF : (Net.part P (Hit F)).length ≤ k*k := by
    refine Nat.le_trans (by_rows F P ?_) (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt ok) size) high)
    intro i _
    exact Nat.le_trans (spoke_count g sh sep sub nd core hit i) (List.Sublist.length_le List.filter_sublist)
  let Bad := fun e => Hit O e ∨ Hit F e
  have lim : (Net.part P Bad).length ≤ 2*k*k+k*k := Nat.le_trans
    (count_union P (fun _ _ v=>v)) (Nat.add_le_add qO qF)
  refine ⟨l,subL,price,Net.part P (fun e=>¬Bad e),List.filter_sublist,?_,?_⟩
  · have sum := Net.balance P Bad
    simp only [Nat.mul_assoc] at sum many lim ⊢
    omega
  intro e he i ic ie
  have nope := (Net.mem.mp he).2
  have yes : i∈L := Net.mem.mpr ⟨ic,Classical.byContradiction fun v =>
    nope (.inl ⟨i,Net.mem.mpr ⟨ic,v⟩,ie⟩)⟩
  have paid : 2 ≤ (Net.part l (R i)).length :=
    Nat.le_of_not_gt fun ltr => nope (.inr ⟨i,Net.mem.mpr ⟨yes,ltr⟩,ie⟩)
  exact .inr (ready sub core (fun _ p=>g.g.properE _ (sub p)) hit ld paid)

end
end Aperture101.Radar

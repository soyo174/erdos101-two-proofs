import ApertureDyad101
/- A star expansion supplies quadratic growth in the following generation. -/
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

def Live (s : List V) (x y : V→K) (Z : Quad V→K×K) (z : Quad V)
    (G k : Nat) (P : List (Quad V)) (W : List V) :=
  W⊆s ∧ W.Nodup ∧ k≤W.length ∧ ∀ i∈W, ∃ e∈P, attends e i ∧ dist s x y Z z e ≤ 4*G*k

def Hit (W : List V) (e : Quad V) := ∃ i∈W, attends e i

theorem ends_le (e : Quad V) (nd : W.Nodup) : (Net.part W (attends e)).length ≤ 4 := by
  refine Nat.le_trans ((Net.cell nd).length_le_of_subset (l₂:=[e.a,e.b,e.c,e.d]) ?_) (by simp)
  intro i hi
  have p := (Net.mem.mp hi).2
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact p

theorem fan_mass (nd : W.Nodup) (cnt : ∀i∈W, 64*k≤(pencil P i).length)
    (big : k ≤ 2*W.length) : 8*k*k≤P.length := by
  have a : mass W (fun _=>64*k) ≤ mass W (fun i=>mass P fun e=>tick (attends e i)) := by
    apply mass_mono
    intro i h
    rw [Harvest.mtick];exact cnt i h
  rw [mass_const,Harvest.flip] at a
  have b : mass P (fun e=>mass W fun i=>tick (attends e i)) ≤ mass P (fun _=>4) := by
    apply mass_mono
    intro e _
    rw [Harvest.mtick];exact ends_le e nd
  rw [mass_const] at b
  have v := Nat.mul_le_mul_right k big
  rw [←Nat.mul_assoc] at a
  rw [Nat.mul_comm W.length,Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at v
  rw [Nat.mul_assoc]
  omega


theorem Descending.list {p : V → Quad V → Nat} (d : Descending p G J U)
    (mj : m≤J) : (U m).Sublist (U J) := by
  suffices claim : ∀n:Nat,J-m≤n → (U m).Sublist (U J) from claim _ (Nat.le_refl _)
  intro n
  induction n generalizing m with
  | zero => intro h;rw [show m=J by omega];exact List.Sublist.refl _
  | succ n ih =>
    intro h
    by_cases eq : m=J
    · rw [eq];exact List.Sublist.refl _
    · rw [d m (by omega)]
      exact List.Sublist.trans List.filter_sublist (ih (m:=m+1) (by omega) (by omega))

theorem first (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (top : U J=t)
    (d : Descending (slot s x y Z) G J U) (w : 4≤G) (hz : z∈U 0) :
    Live s x y Z z G (2^0) (U 0) [z.a] := by
  have a : z∈t := by rw [←top];exact (d.list (Nat.zero_le _)).subset hz
  have b := closed g thin sh sep a
  have lim : dist s x y Z z z ≤4 := by
    unfold dist
    rw [←Harvest.mtick]
    refine Nat.le_trans (mass_mono ?_) b
    intro i _
    unfold meets tick
    grind
  refine ⟨?_,by simp,by simp,?_⟩
  · intro i hi; rw [List.mem_singleton.mp hi];exact (g.g.vertices z a).1
  · intro i hi;rw [List.mem_singleton.mp hi]
    exact ⟨z,hz,.inl rfl,by simp;omega⟩

theorem fan (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (top : U J=t)
    (d : Descending (slot s x y Z) G J U) (w : 4≤G) (mj : m<J)
    (live : Live s x y Z z G (2^m) (U m) W) :
    ∃P⊆U (m+1), P.Nodup ∧ 8*2^(m+1)*2^(m+1)≤P.length ∧
      ∀e∈P, Hit W e ∧ dist s x y Z z e ≤ 4*G*2^(m+1) := by
  obtain ⟨_,nd,many,ask⟩ := live
  let k := 2^(m+1)
  let P := Net.part (U (m+1)) (fun e=>Hit W e ∧ dist s x y Z z e ≤ 4*G*k)
  have base : U (m+1)⊆t := by rw [←top];exact d.subs mj (Nat.le_refl _)
  have un : (U (m+1)).Nodup := g.nd.sublist (by rw [←top];exact d.list mj)
  refine ⟨P,Net.sub _ _,Net.cell un,fan_mass nd
    ?_ (by rw [Nat.pow_succ,Nat.mul_comm];omega),fun e he=>(Net.mem.mp he).2⟩
  intro i hi
  obtain ⟨e,he,ie,old⟩ := ask _ hi
  rw [d m mj] at he
  obtain ⟨em,hq⟩ := Net.mem.mp he
  refine Nat.le_trans (hq i ie) ((Net.cell un).length_le_of_subset ?_)
  intro f hf
  obtain ⟨fm,fi,id⟩ := Net.mem.mp hf
  have p := slot_block g thin sh sep (base em) (base fm) ie fi
    (Nat.le_trans w (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<2 by omega)))) id.symm
  have h := Nat.le_trans (triangle s x y Z z f e) (Nat.add_le_add old p)
  refine Net.mem.mpr ⟨Net.mem.mpr ⟨fm,⟨i,hi,fi⟩,?_⟩,fi⟩
  unfold k
  simp only [Nat.pow_succ,← Nat.mul_assoc] at h ⊢
  rw [Nat.mul_assoc 4 G] at h ⊢
  rw [Nat.mul_assoc 2 G] at h
  omega

end
end Aperture101.Radar

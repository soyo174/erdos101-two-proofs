import ApertureClock101
/- Any chosen role and any rank displacement define a finite permutation. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [LT K]
    {W : List I} {i : V} {j : I→V} {e f : I} {x : I→K} {k n : Nat}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]

def turn (h : Clear W j x) (k:Nat) (e:I) :=
  if u : e∈W then choose (h.tick u k) else e

theorem turns (h : Clear W j x) (k:Nat) (m : e∈W) :
    turn h k e∈W ∧ j (turn h k e)=j e ∧
      index W j x (turn h k e)=(index W j x e+k)%depth W j e := by
  rw [turn,dif_pos m]
  exact choose_spec (h.tick m k)

theorem turn_unique (h : Clear W j x) (m : e∈W) (n : f∈W)
    (eq : turn h k e=turn h k f) : e=f := by
  obtain ⟨_,a,c⟩ := turns h k m
  obtain ⟨_,b,d⟩ := turns h k n
  rw [eq] at a c
  have same := a.symm.trans b
  have i : depth W j e=depth W j f := by unfold depth;rw [same]
  apply h.recover m n same
  rw [i] at c
  exact mod_cancel k (i ▸ h.under m) (h.under n) (c.symm.trans d)

theorem turn_group (h : Clear W j x) (m : e∈W) (k n:Nat) :
    turn h n (turn h k e)=turn h (k+n) e := by
  obtain ⟨a,c,g⟩ := turns h k m
  obtain ⟨b,d,r⟩ := turns h n a
  obtain ⟨f,p,q⟩ := turns h (k+n) m
  apply h.recover b f ((d.trans c).trans p.symm)
  rw [r,g,q]
  unfold depth
  rw [c,Nat.mod_add_mod,Nat.add_assoc]

theorem turn_id (h : Clear W j x) (m : e∈W) : turn h 0 e=e := by
  obtain ⟨a,c,g⟩ := turns h 0 m
  exact h.recover a m c (by rw [g,Nat.add_zero,Nat.mod_eq_of_lt (h.under m)])

theorem full_turn (h : Clear W j x) (k:Nat) :
    (W.map (turn h k)).Perm W := by
  have sub : W.map (turn h k)⊆W := by
    intro i hi
    obtain ⟨e,p,rfl⟩ := List.mem_map.mp hi
    exact (turns h k p).1
  have nd := injective_map101 (f:=turn h k) h.uniq (fun _ m _ n=>turn_unique h m n)
  exact (List.perm_ext_iff_of_nodup nd h.uniq).mpr
    (fun _=>⟨fun i=>sub i,fun i=>cover sub (by simp) nd i⟩)

theorem stationary (h : Clear W j x) (k:Nat) (p:I→Nat) :
    mass W (fun e=>p (turn h k e))=mass W p := by
  simpa only [mass,List.map_map,Function.comp_def] using mass_perm (full_turn h k) p

def wraps (W : List I) (j : I→V) (x : I→K) (k : Nat) (e : I) :=
  depth W j e≤index W j x e+k

theorem regular (h : Clear W j x) (m : e∈W)
    (p : ¬ wraps W j x k e) :
    index W j x (turn h k e)=index W j x e+k ∧ x e ≤ x (turn h k e) := by
  obtain ⟨u,b,d⟩ := turns h k m
  rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge p)] at d
  refine ⟨d,?_⟩
  have := h.rise u b
  grind


theorem wraps_row (h : Clear W j x) (i:V) (k:Nat) :
    mass W (fun e=>tick (j e=i ∧ wraps W j x k e)) ≤ k := by
  rw [Harvest.mtick]
  let T := part W (fun e=>j e=i ∧ wraps W j x k e)
  let code := fun e=>depth W j e-1-index W j x e
  have nd : (T.map code).Nodup := by
    apply injective_map101 (cell h.uniq)
    intro e m f n eq
    obtain ⟨u,a,_⟩ := mem.mp m
    obtain ⟨v,b,_⟩ := mem.mp n
    apply h.recover u v (a.trans b.symm)
    have ed : depth W j e=depth W j f := by unfold depth;rw [a,b]
    have := h.under u
    have := h.under v
    unfold code at eq
    omega
  have sub : T.map code ⊆ List.range k := by
    intro i hi
    obtain ⟨e,p,rfl⟩ := List.mem_map.mp hi
    obtain ⟨m,_,d⟩ := mem.mp p
    have := h.under m
    unfold wraps at d
    exact List.mem_range.mpr (by unfold code;omega)
  simpa only [List.length_map,List.length_range] using nd.length_le_of_subset sub

theorem wraps_count (h : Clear W j x) (k:Nat) {s:List V} (p : ∀e∈W,j e∈s) :
    mass W (fun e=>tick (wraps W j x k e)) ≤ s.length*k := by
  have d : mass W (fun e=>tick (wraps W j x k e)) ≤
      mass W (fun e=>mass s (fun i=>tick (j e=i ∧ wraps W j x k e))) := by
    apply mass_mono
    intro e he
    rw [Harvest.mtick]
    unfold tick
    split
    · rename_i g
      exact List.length_pos_of_mem (mem.mpr ⟨p _ he,rfl,g⟩ :
        j e∈part s (fun i=>j e=i ∧ wraps W j x k e))
    exact Nat.zero_le _
  rw [Harvest.flip] at d
  rw [←mass_const s]
  exact Nat.le_trans d (mass_mono fun i _=>wraps_row h i k)

end
end Aperture101.Meridian

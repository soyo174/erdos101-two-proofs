import AperturePopulation101
/- Two consecutive waves emanating from every label of an interior mark. -/
namespace Aperture101.Horizon
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}

variable {A N L : Nat} {Tag : Type} {aa bb cc : V→Tag} {l : List V}

open Burst Radar
variable {B D k J G : Nat} {U : Nat→List (Quad V)} {W : List (Quad V)}

def ball (s : List V) (t : List (Quad V)) (x y : V→K)
    (Z : Quad V→K×K) (z : Quad V) (L : Nat) :=
  part t (fun e=>dist s x y Z z e≤L)

def Branch (P : List (Quad V)) (n : Nat) (i : V) :=
  ∃Q⊆P,Q.Nodup ∧ 64*n≤Q.length ∧ ∀f∈Q, attends f i ∧
    ∀j, attends f j → 64*n≤(pencil P j).length

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Board.ins (h : Board s t x y Z A D J U) (jm : m≤J) : (U m).Sublist t :=
  (h.track.list jm).trans h.inside

theorem Board.step (h : Board s t x y Z A D J U)
    (jm : m<J) (em : e∈U m) (ie : attends e i) :
    ∃Q⊆U (m+1), Q.Nodup ∧ 64*2^(m+1)≤Q.length ∧
      ∀f∈Q, attends f i ∧ dist s x y Z e f ≤ 2*(origin D*2^(m+1)) := by
  have g := h.arena
  have base := h.ins jm
  have un := g.graph.nd.sublist base
  rw [h.track m jm] at em
  obtain ⟨en,entry⟩ := mem.mp em
  have p : 4≤origin D := by unfold origin;have := h.pos;omega
  refine ⟨_,sub _ _,cell un,entry i ie,?_⟩
  intro f fm
  obtain ⟨fn,fi,id⟩ := mem.mp fm
  exact ⟨fi,slot_block g.graph h.thin g.shines g.gap (base.subset en) (base.subset fn)
    ie fi (Nat.le_trans p (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))) id.symm⟩

theorem Board.branch (h : Board s t x y Z A D J U) (jm : m+2≤J)
    (he : e∈U 0) (ie : attends e i) (near : dist s x y Z z e≤k) :
    Branch (ball s t x y Z z (k+12*(origin D*2^m))) (2^m) i := by
  have ht := h.track.subs (Nat.zero_le m) (by omega : m≤J) he
  obtain ⟨Q,q,nd,many,fst⟩ := h.step (by omega : m<J) ht ie
  have grow : 64*2^m≤Q.length := by rw [Nat.pow_succ,← Nat.mul_assoc] at many;omega
  have hq : ∀f∈Q, dist s x y Z z f≤k+4*(origin D*2^m) := by
    intro f hf
    have u := Nat.le_trans (triangle s x y Z z f e) (Nat.add_le_add near (fst _ hf).2)
    simp only [Nat.pow_succ,←Nat.mul_assoc] at u ⊢
    rw [Nat.mul_assoc 2 (origin D)] at u
    rw [Nat.mul_assoc 4 (origin D)]
    omega
  refine ⟨Q,?_,nd,grow,?_⟩
  · intro f hf
    exact mem.mpr ⟨(h.ins (by omega : m+1≤J)).subset (q hf),Nat.le_trans (hq _ hf) (by omega)⟩
  intro f hf
  refine ⟨(fst _ hf).1,?_⟩
  intro j jf
  obtain ⟨T',tq,nn,big,snd⟩ := h.step jm (q hf) jf
  have zt : 64*2^m≤T'.length := by
    simp only [Nat.pow_succ,←Nat.mul_assoc] at big; omega
  refine Nat.le_trans zt (nn.length_le_of_subset ?_)
  intro r' hr
  have p := Nat.le_trans (triangle s x y Z z r' f) (Nat.add_le_add (hq _ hf) (snd _ hr).2)
  refine mem.mpr ⟨mem.mpr ⟨(h.ins jm).subset (tq hr),?_⟩,(snd _ hr).1⟩
  simp only [Nat.pow_succ,←Nat.mul_assoc] at p ⊢
  rw [Nat.mul_assoc 2 (origin D),Nat.mul_assoc 4 (origin D)] at p
  rw [Nat.mul_assoc 12 (origin D)]
  omega

end
end Aperture101.Horizon

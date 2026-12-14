import ApertureFortify101
/- Uniform radius-independent constants, including at boundary scales. -/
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

def scale (A D : Nat) := 1+Burst.toll A (8*D)*(1+12*origin D)
def limitSize (A D : Nat) := 2*scale A D*scale A D
def radius (A D : Nat) := 8*origin D*scale A D
def roof (A D : Nat) := 1+24*origin D*scale A D

theorem numbers (pk : 4≤k)
    (large : radius A D*k≤n) (width : n<origin D*2^J) :
    ∃ m:Nat, m+2≤J ∧ k≤2^m ∧
      k+12*(origin D*2^m) ≤ roof A D*k ∧
      ∀w:Nat, w≤Burst.toll A (8*D)*(k+12*(origin D*2^m)) →
        w≤limitSize A D*k ∧ 2*k*w<8*2^m*2^m := by
  have pc : 0<scale A D := by unfold scale;omega
  have kc : k≤scale A D*k := Nat.le_mul_of_pos_left k pc
  obtain ⟨m,_,lb,ub⟩ := ceiling (by decide : 0<1) (by omega : 1≤scale A D*k)
  rw [Nat.one_mul] at lb ub
  have second := Nat.mul_le_mul_left (4*origin D) ub
  rw [show 4*origin D*(2*(scale A D*k))=radius A D*k by unfold radius;grind] at second
  have cmp : m+2≤J := by
    by_cases a : J≤m+2
    · have back := Nat.mul_le_mul_left (origin D) (Nat.pow_le_pow_right
        (by decide : 0<2) a)
      rw [show origin D*2^(m+2) = 4*origin D*2^m by rw [Nat.pow_add];grind] at back
      omega
    · omega
  have up := Nat.mul_le_mul_left (12*origin D) ub
  refine ⟨m,cmp,by omega,?_,?_⟩
  · rw [show roof A D*k=k+12*origin D*(2*(scale A D*k)) by unfold roof;grind,
        ←Nat.mul_assoc 12]
    omega
  intro w pay
  have gap : k+12*(origin D*2^m)≤(1+12*origin D)*2^m := by
    rw [Nat.add_mul,Nat.one_mul,←Nat.mul_assoc 12]
    omega
  have small : w≤scale A D*2^m := by
    have r := Nat.le_trans pay (Nat.mul_le_mul_left _ gap)
    unfold scale
    rw [Nat.add_mul,Nat.mul_assoc (Burst.toll A (8*D))]
    omega
  constructor
  · have r := Nat.le_trans small (Nat.mul_le_mul_left _ ub)
    rw [show limitSize A D*k=scale A D*(2*(scale A D*k)) by unfold limitSize;grind]
    exact r
  have mpos : 0<2^m := Nat.pow_pos (by omega)
  have r := Nat.mul_le_mul_left (2*k) small
  have b := Nat.mul_lt_mul_of_pos_right
    (show 2*(scale A D*k)<8*2^m by omega) mpos
  rw [show 2*k*(scale A D*2^m)=2*(scale A D*k)*2^m by grind] at r
  omega


def Patch (s : List V) (t W : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (A D k : Nat) (z : Quad V) (u : List V) (F : List (Quad V)) :=
  u.Sublist s ∧ F.Sublist t ∧ u.length≤limitSize A D*k ∧
  FrameGraph u F (point x y) ∧ ThinLines u (point x y) ∧
  (∀i∈u,2*k≤(pencil F i).length) ∧
  (∀e∈F, dist s x y Z z e≤roof A D*k) ∧
  (∀e∈W, dist s x y Z z e≤k → e∈F)

theorem Board.shell (h : Board s t x y Z A D J U) (pk : 4≤k)
    (hz : z∈U 0) (room : radius A D*k≤s.length) :
    ∃u F, Patch s t (U 0) x y Z A D k z u F := by
  let ar := h.arena
  have zj := h.track.subs (Nat.zero_le J) (Nat.le_refl _) hz
  have mark := ar.top (h.inside.subset zj) (h.centers _ zj)
  obtain ⟨m,mj,kb,bd,bill⟩ := numbers pk room h.width
  let R := k+12*(origin D*2^m)
  let l := part s (Flash s t x y Z z R)
  let P := ball s t x y Z z R
  have ls : l.Sublist s := List.filter_sublist
  have pt : P.Sublist t := List.filter_sublist
  have incl (e : Quad V) (he : e∈P) (i : V) (a : attends e i) : i∈l :=
    mem.mpr ⟨incident_mem ar.graph (pt.subset he) a,e,pt.subset he,a,(mem.mp he).2⟩
  have fr := ar.graph.restrict ls pt (fun e he => by
    have o := incl e he
    exact ⟨o _ (.inl rfl),o _ (.inr (.inl rfl)),o _ (.inr (.inr (.inl rfl))),
      o _ (.inr (.inr (.inr rfl)))⟩)
  have sh : Shines P x y Z := fun _ e=>ar.shines _ (pt.subset e)
  have sep : Gap dots P x := fun _ e _ f=>ar.gap _ (pt.subset e) _ (pt.subset f)
  obtain ⟨cnt,cheap⟩ := bill l.length (mark.halo ar.size R)
  obtain ⟨u,F,ul,fp,g,md,catch'⟩ := fortify fr sh sep kb cheap
  refine ⟨u,F,ul.trans ls,fp.trans pt,Nat.le_trans ul.length_le cnt,g,
    thin_down h.thin (ul.trans ls),md,fun _ a=>Nat.le_trans (mem.mp (fp.subset a)).2 bd,?_⟩
  intro e he span
  have pe : e∈P :=
    mem.mpr ⟨(h.ins (Nat.zero_le J)).subset he,Nat.le_trans span (by unfold R;omega)⟩
  exact catch' _ pe (fun i a=>h.branch mj he a span)

end
end Aperture101.Horizon

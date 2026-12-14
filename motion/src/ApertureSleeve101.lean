import ApertureShell101
/- Keep the two generations, so every earlier shell embeds in later ones. -/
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

theorem Board.second (h : Board s t x y Z A D J U) (jm : m+2≤J)
    (he : e∈U m) (ie : attends e i) (near : dist s x y Z z e≤k) :
    Branch (ball s (U (m+2)) x y Z z (k+12*(origin D*2^m))) (2^m) i := by
  obtain ⟨Q,q,nd,many,fst⟩ := h.step (by omega : m<J) he ie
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
    exact mem.mpr ⟨h.track.subs (by omega : m+1≤m+2) jm (q hf),Nat.le_trans (hq _ hf) (by omega)⟩
  intro f hf
  refine ⟨(fst _ hf).1,?_⟩
  intro j jf
  obtain ⟨T',tq,nn,big,snd⟩ := h.step jm (q hf) jf
  have zt : 64*2^m≤T'.length := by
    simp only [Nat.pow_succ,←Nat.mul_assoc] at big; omega
  refine Nat.le_trans zt (nn.length_le_of_subset ?_)
  intro r' hr
  have p := Nat.le_trans (triangle s x y Z z r' f) (Nat.add_le_add (hq _ hf) (snd _ hr).2)
  refine mem.mpr ⟨mem.mpr ⟨tq hr,?_⟩,(snd _ hr).1⟩
  simp only [Nat.pow_succ,←Nat.mul_assoc] at p ⊢
  rw [Nat.mul_assoc 2 (origin D),Nat.mul_assoc 4 (origin D)] at p
  rw [Nat.mul_assoc 12 (origin D)]
  omega

structure Sleeve (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (A D J : Nat) (U : Nat→List (Quad V))
    (k : Nat) (z : Quad V) (u : List V) (F : List (Quad V)) : Prop where
  patch : Patch s t (U 0) x y Z A D k z u F
  stages : ∃m:Nat,m+2≤J ∧ k≤2^m ∧ 2^(m+2)≤roof A D*k ∧
    F.Sublist (U (m+2)) ∧ (∀e∈U m,dist s x y Z z e≤k → e∈F)

theorem Board.sleeve (h : Board s t x y Z A D J U) (pk : 4≤k)
    (hz : z∈U 0) (room : radius A D*k≤s.length) :
    ∃u F, Sleeve s t x y Z A D J U k z u F := by
  let ar := h.arena
  have zj := h.track.subs (Nat.zero_le J) (Nat.le_refl _) hz
  have mark := ar.top (h.inside.subset zj) (h.centers _ zj)
  obtain ⟨m,mj,kb,bd,bill⟩ := numbers pk room h.width
  let R := k+12*(origin D*2^m)
  let l := part s (Flash s t x y Z z R)
  let P := ball s (U (m+2)) x y Z z R
  have ls : l.Sublist s := List.filter_sublist
  have pu : P.Sublist (U (m+2)) := List.filter_sublist
  have pt : P.Sublist t := pu.trans (h.ins mj)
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

  have all : ∀e∈U m, dist s x y Z z e≤k → e∈F := by
    intro e he span
    have pe : e∈P := mem.mpr ⟨h.track.subs (by omega : m≤m+2) mj he,
      Nat.le_trans span (by unfold R;omega)⟩
    exact catch' _ pe (fun i a=>h.second mj he a span)
  have large : 2^(m+2)≤roof A D*k := by
    have ge : 4≤12*origin D := by unfold origin;have := h.pos;omega
    have p := Nat.mul_le_mul_right (2^m) ge
    rw [Nat.mul_assoc 12] at p
    rw [Nat.pow_add,Nat.mul_comm]
    omega
  refine ⟨u,F,⟨ul.trans ls,fp.trans pt,Nat.le_trans ul.length_le cnt,g,
    thin_down h.thin (ul.trans ls),md,fun _ a=>Nat.le_trans (mem.mp (fp.subset a)).2 bd,
    fun _ he=>all _ (h.track.subs (Nat.zero_le _) (by omega : m≤J) he)⟩,
      m,mj,kb,large,fp.trans pu,all⟩

variable {v : List V}

theorem Board.nested (h : Board s t x y Z A D J U)
    (h1 : Sleeve s t x y Z A D J U k z l P)
    (h2 : Sleeve s t x y Z A D J U n f v Q)
    (pk : 0<k) (wide : dist s x y Z f z + roof A D*k ≤ n) : l⊆v ∧ P⊆Q := by
  obtain ⟨m,mo,_,hu,p1,_⟩ := h1.stages
  obtain ⟨m',mj,wn,_,_,p2⟩ := h2.stages
  have mm' : m+2≤m' := by
    by_cases bad : m'≤m+1
    · have ub := Nat.pow_le_pow_right (by decide : 0<2) bad
      rw [Nat.pow_succ] at hu
      have pos : 0<2^(m+1) := Nat.pow_pos (by omega)
      omega
    · omega
  obtain ⟨_,_,_,_,_,md,small,_⟩ := h1.patch
  obtain ⟨_,_,_,fr,_⟩ := h2.patch
  have sub : P⊆Q := by
    intro e he
    apply p2 _ (h.track.subs mm' (by omega : m'≤J) (p1.subset he))
    exact Nat.le_trans (triangle s x y Z f e z)
      (Nat.le_trans (Nat.add_le_add_left (small e he) _) wide)
  refine ⟨?_,sub⟩
  intro i hi
  have b := md i hi
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (by omega : 0<(pencil P i).length)
  exact incident_mem fr (sub (mem.mp he).1) (mem.mp he).2

end
end Aperture101.Horizon

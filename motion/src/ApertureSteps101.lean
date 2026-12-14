import ApertureDrift101
/- Transcendence increments inside overlapping charts. -/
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

open Drift

def book (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K) :=
  Trace.controls s x y ++ Trace.controls t (fun e=>(Z e).1) (fun e=>(Z e).2)

variable {u : Quad V→Nat→List V} {F : Quad V→Nat→List (Quad V)}
  {S : K→Prop}

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem listed {P : K→Prop} :
    (∀a∈book s t x y Z,P a) ↔
      (∀i∈s,P (x i) ∧ P (y i)) ∧ (∀e∈t,P (Z e).1 ∧ P (Z e).2) := by
  simp only [book,Trace.controls,List.mem_append,List.mem_map]
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem smaller (a : l⊆s) (b : P⊆t) : book l P x y Z ⊆ book s t x y Z := by
  have h := (@listed _ _ s t x y Z (fun v=>v∈book s t x y Z)).mp (fun _ j=>j)
  exact listed.mpr ⟨fun _ c=>h.1 _ (a c),fun _ e=>h.2 _ (b e)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Profile.degree (h : Profile s t x y Z L k z) (S : K→Prop) :
    ∃b:List K, b⊆book s t x y Z ∧ b.length≤8192*L ∧
      FiniteOver (Gen S b) (Gen S (book s t x y Z)) := by
  obtain ⟨_,_,_,p,incl,cost,_,_,_,_,_,_,_,press⟩ := h
  let b := Trace.controls p x y
  have pin (i : V) (a : i∈p) : Gen S b (x i) ∧ Gen S b (y i) :=
    ⟨Gen.has _ (List.mem_append.mpr (.inl (List.mem_map_of_mem a))),
      Gen.has _ (List.mem_append.mpr (.inr (List.mem_map_of_mem a)))⟩
  obtain ⟨T,base,sub,w,v,r,_,cover⟩ := press _ (Gen.base S b) pin
  have f : FiniteOver (Gen S b) T := ⟨r,fun _ a=>cover _ a⟩
  refine ⟨b,?_,?_,f.thin (Gen.into base (fun _ a=>sub _ (Gen.sub _ _ a)) (listed.mpr ⟨w,v⟩))⟩
  · intro z hz
    apply List.mem_append.mpr
    apply Or.inl
    rcases List.mem_append.mp hz with a|a
    · exact List.mem_append.mpr (.inl (List.map_subset x incl a))
    · exact List.mem_append.mpr (.inr (List.map_subset y incl a))
  · unfold b;rw [Trace.control_size];omega

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Atlas.jumps (h : Atlas s t W x y Z A D u F) (S : K→Prop)
    (c : Nat→Quad V) (r : Nat→Nat) (m : Nat)
    (a : ∀j≤m,runs s W A D (c j) (r j))
    (p : ∀j<m,dist s x y Z (c (j+1)) (c j) + roof A D * r j ≤ r (j+1)) :
    Drift.jumps (fun j=>Gen S (book (u (c j) (r j)) (F (c j) (r j)) x y Z)) m
      ≤ 8192*limitSize A D := by
  obtain ⟨b,_,cost,g⟩ := (h.rich _ _ (a m (Nat.le_refl _))).2.degree S
  refine Nat.le_trans (strict_count _ ?_ g) cost
  intro j hj
  have nest := h.nest _ _ _ _ (a j (by omega)) (a (j+1) hj) (p j hj)
  exact smaller nest.1 nest.2


omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem level (R : Nat→K→Prop) (h : Drift.jumps R n < n) :
    ∃j<n,FiniteOver (R j) (R (j+1)) := by
  apply Classical.byContradiction
  intro no
  have cost (i:Nat) (hi:i≤n) : Drift.jumps R i=i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have v : ¬FiniteOver (R i) (R (i+1)) := fun g=>no ⟨i,hi,g⟩
      rw [Drift.jumps,ih (by omega),tick,if_pos v]
  have := cost n (Nat.le_refl _)
  omega

theorem Atlas.level (h : Atlas s t W x y Z A D u F) (S : K→Prop)
    (hz : z∈W) (r : Nat→Nat) (m : Nat)
    (base : 4≤r 0) (cost : 8192*limitSize A D<m)
    (p : ∀j<m,(1+roof A D)*r j ≤ r (j+1))
    (room : radius A D*r m≤s.length) :
    ∃j<m,FiniteOver
      (Gen S (book (u z (r j)) (F z (r j)) x y Z))
      (Gen S (book (u z (r (j+1))) (F z (r (j+1))) x y Z)) := by
  have high (i j:Nat) (a:i≤j) (b:j≤m) : r i≤r j := by
    induction j with
    | zero => rw [show i=0 by omega];exact Nat.le_refl _
    | succ j ih =>
      by_cases c : i=j+1
      · rw [c];exact Nat.le_refl _
      have f := p j b
      rw [Nat.add_mul,Nat.one_mul] at f
      have := ih (by omega) (by omega)
      omega
  have fit (j:Nat) (p':j≤m) : runs s W A D z (r j) :=
    ⟨hz,Nat.le_trans base (high _ _ (Nat.zero_le j) p'),
      Nat.le_trans (Nat.mul_le_mul_left _ (high _ m p' (Nat.le_refl _))) room⟩
  have ar := h.arena
  have zz := close_self ar.graph h.thin ar.shines ar.gap (h.sub.subset hz)
  refine Horizon.level (fun j=>Gen S (book (u z (r j)) (F z (r j)) x y Z)) (n:=m)
    (Nat.lt_of_le_of_lt (h.jumps S (fun _=>z) r m fit ?_) cost)
  intro j hj
  have bound := p j hj
  rw [Nat.add_mul,Nat.one_mul] at bound
  have := (fit j (by omega)).2.1
  omega

end
end Aperture101.Horizon

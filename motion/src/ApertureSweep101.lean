import ApertureCascade101
/- One-sided counting over a closed interval. Coincident chips count with multiplicity. -/
namespace Aperture101.Burst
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

def segment (u : List M) (p : M→K) (a b : K) := part u fun e=>a≤p e ∧ p e≤b

def pays (u : List M) (p : M→K) (s : List V) (q : V→K) (H : Nat) (e : M) :=
  ∀ b:K, (segment s q (p e) b).length≤H*(segment u p (p e) b).length

omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pays_defect {u : List M} {p : M→K} {q : V→K} {e : M} (h : ¬ pays u p s q H e) :
    ∃b,H*(segment u p (p e) b).length < (segment s q (p e) b).length := by
  apply Classical.byContradiction
  intro miss;apply h
  exact fun b=>Nat.le_of_not_gt fun v=>miss ⟨b,v⟩

theorem sweep (u : List M) (p : M→K) (s : List V) (q : V→K) (H : Nat)
    (nd : u.Nodup) (sd : s.Nodup) :
    H*(part u (fun e=>¬pays u p s q H e)).length ≤ s.length := by
  have count (N : Nat) (S : List M) (T : List V) (small : S.length ≤ N) (sn : S.Nodup)
      (tn : T.Nodup) (inc : S⊆u) (bad : ∀ e∈S, ¬pays u p T q H e) :
      H*S.length ≤ T.length := by
    induction N generalizing S T with
    | zero => simp [show S.length=0 by omega]
    | succ N ih =>
      by_cases nil : S=[]
      · simp [nil]
      obtain ⟨e,a,low⟩ := Radar.high nil (fun m=> -p m)
      obtain ⟨b,v⟩ := pays_defect (bad e a)
      have pb : p e≤b := by
        have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) v
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
        obtain ⟨_,m,h⟩ := mem.mp hi
        exact Std.le_trans m h
      let L := fun j=>p j≤b
      let M' := fun i=>q i≤b
      have left : (part S L).length ≤ (segment u p (p e) b).length := by
        apply (cell sn).length_le_of_subset
        intro j hj
        obtain ⟨m,h⟩ := mem.mp hj
        have u := low _ m
        exact mem.mpr ⟨inc m,by grind,h⟩
      have small' := balance S L
      have positive := List.length_pos_of_mem (mem.mpr ⟨a,pb⟩ : e∈part S L)
      have right : H*(part S (fun j=>¬L j)).length≤(part T fun i=>¬M' i).length := by
        refine ih _ _ (by omega) (cell sn) (cell tn) (List.Subset.trans (sub _ _) inc) ?_
        intro j hj duty
        obtain ⟨p',d⟩ := mem.mp hj
        unfold L at d
        apply bad j p'
        intro c
        refine Nat.le_trans ((cell tn).length_le_of_subset ?_) (duty c)
        intro i hi
        obtain ⟨a',w⟩ := mem.mp hi
        exact mem.mpr ⟨mem.mpr ⟨a',by unfold M';grind⟩,w⟩
      have total := balance T M'
      have trunc : (segment T q (p e) b).length ≤ (part T M').length :=
        (cell tn).length_le_of_subset fun _ f=>mem.mpr ⟨(mem.mp f).1,(mem.mp f).2.2⟩
      rw [←small',Nat.mul_add]
      have l := Nat.mul_le_mul_left H left
      omega
  exact count _ _ _ (Nat.le_refl _) (cell nd) sd (sub _ _) (fun _ h=>(mem.mp h).2)

def Sign (σ : K) := σ=1 ∨ σ= -1

def cross (x y : V→K) (i j : V) := (y j-y i)*(x j-x i)⁻¹

def paid (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (H : Nat) (i : V) (σ : K) :=
  pays (pencil t i) (fun e=>σ*(Z e).1) s (fun j=>σ*cross x y i j) H

def good (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (H : Nat) (e : Quad V) :=
  ∀ i, attends e i → ∀σ, Sign σ → paid s t x y Z H i σ e


theorem one_star (x y : V→K) (Z : Quad V→K×K) (H : Nat) (i : V)
    (nd : t.Nodup) (sd : s.Nodup) :
    H*(part t fun e=>attends e i ∧ ∃σ, Sign σ ∧ ¬paid s t x y Z H i σ e).length≤
      2*s.length := by
  let B σ := fun e=>¬paid s t x y Z H i σ e
  have cost σ : H*(part (pencil t i) (B σ)).length ≤ s.length :=
    sweep (pencil t i) (fun e=>σ*(Z e).1) s (fun j=>σ*cross x y i j) H (cell nd) sd
  have m : (part t fun e=>attends e i ∧ ∃σ, Sign σ ∧ ¬paid s t x y Z H i σ e).length ≤
      (part (pencil t i) (fun e=>B 1 e ∨ B (-1) e)).length := by
    apply (cell nd).length_le_of_subset
    intro e h
    obtain ⟨a,v,σ,j,k⟩ := mem.mp h
    refine mem.mpr ⟨mem.mpr ⟨a,v⟩,?_⟩
    rcases j with rfl|rfl
    · exact .inl k
    · exact .inr k
  have lim := Radar.count_union (pencil t i) (p:=fun e=>B 1 e ∨ B (-1) e)
    (q:=B 1) (w:=B (-1)) (fun _ _ a=>a)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans m lim)) ?_
  rw [Nat.mul_add,Nat.two_mul]
  exact Nat.add_le_add (cost _) (cost _)

theorem deleted (g : FrameGraph s t (point x y)) (Z : Quad V→K×K) (H : Nat) :
    H*(part t fun e=>¬good s t x y Z H e).length ≤ s.length*(2*s.length) := by
  let B := fun i e=> attends e i ∧ ∃σ, Sign σ ∧ ¬paid s t x y Z H i σ e
  have m : (part t fun e=>¬good s t x y Z H e).length ≤
      mass t (fun e=>mass s fun i=>tick (B i e)) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e he
    rw [Harvest.mtick]
    unfold tick
    split
    · rename_i h
      apply Nat.le_of_not_gt
      intro q
      apply h
      intro i v σ o
      apply Classical.byContradiction;intro u
      have z := List.length_pos_of_mem (mem.mpr ⟨incident_mem g he v,v,σ,o,u⟩ :
        i∈part s (fun i=>B i e))
      omega
    · omega
  rw [Harvest.flip] at m
  have scale (l:List V) (f:V→Nat) : H*mass l f=mass l (fun j=>H*f j) := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [CapAD101.mass_cons,Nat.mul_add,ih]
  refine Nat.le_trans (Nat.mul_le_mul_left H m) ?_
  rw [scale,←mass_const s]
  apply mass_mono
  intro i _
  rw [Harvest.mtick]
  exact one_star _ _ _ _ _ g.nd g.nv

end
end Aperture101.Burst

import AbelUniform101

/-! A metric-free small net for all high-frequency C labels. The net
and its signed certificates are fixed before ANY group or assignments. -/
namespace Array101.Abel.Lattice
open Lean.Grind Classical Aperture101 Array101.Hol
noncomputable section
set_option maxHeartbeats 1500000
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {m n : Nat}

def close (t : List E) (r : Row V E) (B : Nat) (x y : V) :=
  ∃ w : List (E × Int), (∀ v ∈ w, v.1 ∈ t) ∧ load w ≤ B ∧
      ∀ {G : Type} [IntModule G] (a b c : V → G), signed r w a b c = c x - c y

def related (t : List E) (r : Row V E) (B : Nat) (x y : V) :=
  x = y ∨ close t r B x y ∨ close t r B y x

theorem greedy (P : V → V → Prop) (refl : ∀ x, P x x) (sym : ∀ x y, P x y → P y x)
    (s : List V) :
    ∃ w : List V, w.Sublist s ∧ (∀ x ∈ s, ∃ y ∈ w, P x y) ∧
      ∀ x ∈ w, ∀ y ∈ w, P x y → x = y := by
  induction s with
  | nil => exact ⟨[],.refl _,by simp,by simp⟩
  | cons i s ih =>
    obtain ⟨w,sub,hit,sep⟩ := ih
    by_cases h : ∃ j ∈ w, P i j
    · refine ⟨w,sub.cons i,?_,sep⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|inS
      · exact h
      exact hit _ inS
    refine ⟨i::w,sub.cons_cons i,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|inS
      · exact ⟨_,by simp,refl _⟩
      obtain ⟨y,hy,r⟩ := hit _ inS
      exact ⟨_,by simp [hy],r⟩
    intro x hx y hy p
    rcases List.mem_cons.mp hx with rfl|xw <;> rcases List.mem_cons.mp hy with rfl|yw
    · rfl
    · exact False.elim (h ⟨_,yw,p⟩)
    · exact False.elim (h ⟨_,xw,sym _ _ p⟩)
    exact sep _ xw _ yw p

def heavy (t : List E) (r : Row V E) (n d : Nat) (x : V) :=
  n ≤ d*frequency t r.C x

theorem insideRows {d : Nat} (clean : t.Nodup) (nd : s.Nodup)
    (active : ∀ x ∈ s, heavy t r n d x) :
    s.length*n ≤ d * (select t (fun e => r.C e ∈ s)).length := by
  let v := fun x => select t (fun e => r.C e = x)
  have many : ∀ x ∈ s, n ≤ d*(v x).length := active
  apply Nat.le_trans (tagsRich many)
  apply Nat.mul_le_mul_left
  apply charge (f:=fun p => p.2) (tagsClean nd (fun _ _ => List.filter_sublist.nodup clean))
  · intro z hz
    obtain ⟨a,b⟩ := tagged.mp hz
    obtain ⟨inT,eq⟩ := selected.mp b
    exact selected.mpr ⟨inT,eq ▸ a⟩
  intro z hz y hy eq
  exact Prod.ext (((selected.mp (tagged.mp hz).2).2).symm.trans
    ((congrArg r.C eq).trans (selected.mp (tagged.mp hy).2).2)) eq

open CapVal101 CapViewAD101
open Aperture101.Net (dots Shines)
open CapAD101 (Quad)
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def Compression (V K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Prop :=
  ∀ d k : Nat, 0 < d → 0 < k → ∃ M B : Nat,
    ∀ {s : List V} {l : List (Quad V)} {x y : V → K} {Z},
      M ≤ s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      Shines l x y Z → Gap dots l x →
      ∃ w : List V, w.Sublist (select s (heavy l dots s.length d)) ∧
        k*w.length < s.length ∧
        ∀ i ∈ s, heavy l dots s.length d i → ∃ j ∈ w, related l dots B i j

theorem compress (h : LocalExchange V K) : Compression V K := by
  intro d k hd hk
  obtain ⟨M,B,test⟩ := h (k*d) (Nat.mul_pos hk hd)
  refine ⟨M,B,?_⟩
  intro s l x y Z large fr thin sh gap
  obtain ⟨w,sub,net,sep⟩ := greedy (related l dots B) (fun i => Or.inl rfl)
    (fun _ _ h => by rcases h with e|a|b; exact Or.inl e.symm; exact .inr (.inr a); exact .inr (.inl b))
    (select s (heavy l dots s.length d))
  refine ⟨w,sub,?_,fun i hi a => net _ (selected.mpr ⟨hi,a⟩)⟩
  apply Nat.lt_of_not_ge
  intro big
  have inside := insideRows fr.nd (sub.nodup (List.filter_sublist.nodup fr.nv))
    (r:=dots) (d:=d) (n:=s.length) (fun i hi => (selected.mp (sub.subset hi)).2)
  let F := select l (fun e => e.c ∈ w)
  have fl : F.Sublist l := List.filter_sublist
  have dense : s.length^2 ≤ k*d*F.length := by
    rw [Nat.pow_two,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ big)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ inside
  have R := fr.restrict (List.Sublist.refl _) fl (fun _ e => fr.g.vertices _ (fl.subset e))
  obtain ⟨e,he,j,hj,ne,v,mem,load,eq⟩ := test (Z:=Z) large R thin
    (fun i hi => sh i (fl.subset hi))
    (fun i hi f hf => gap i (fl.subset hi) f (fl.subset hf)) dense
  exact ne (sep _ (selected.mp he).2 _ (selected.mp hj).2
    (.inr (.inl ⟨v,fun _ u => fl.subset (mem _ u),load,eq⟩)))

theorem collapsed (take : Hol.Physical.Pick V K) (law : NoCode V K) :
    Compression V K := compress (bounded take law)

end
end Array101.Abel.Lattice

#print axioms Array101.Abel.Lattice.collapsed
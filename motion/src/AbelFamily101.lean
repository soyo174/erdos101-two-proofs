import AbelPrune101
/-! Dense synchronized grids of actual marks from a single injective
role and arbitrary abelian group; the HJ data are chosen first. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}


def priceAt (d : Nat) := price (shade (shade d))
def slopeAt (d : Nat) := slope (shade (shade d))
def rate (d m : Nat) := 2*cost (slopeAt d) (priceAt d) m
def start (d m : Nat) (hj : HJ m (rate d m)) :=
  threshold (slopeAt d) hj.coords.length (priceAt d) 1
def fee (d m : Nat) (hj : HJ m (rate d m)) := 2*hj.patterns.length*priceAt d

structure Family (s : List V) (t : List E) (r : Row V E) (a b c : V → G)
    (h : G) (W : List (G × G)) (l : List E) (k D : Nat) where
  sub : l.Sublist t
  nonzero : h ≠ 0
  clean : W.Nodup
  count : s.length*s.length ≤ D*W.length
  code : Code l r (a ∘ r.A) (b ∘ r.B) (c ∘ r.C)
  grid : ∀ z ∈ W, Grid l (a ∘ r.A) (b ∘ r.B) z.1 z.2 h k

omit [IntModule G] in
theorem avail {s : List V} (a : V → G) :
    (tidy (s.map a)).length ≤ s.length := by
  simpa only [List.length_map] using shorter (s.map a)

omit [IntModule G] in
theorem inTidy {s : List V} {v : V} (hv : v ∈ s) (a : V → G) :
    a v ∈ tidy (s.map a) := mem_tidy.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)

theorem Weak.blocks (h : Weak t r a b c)
    (hj : HJ m (rate d m)) (pd : 0 < d) (sn : s.Nodup) (nd : t.Nodup)
    (big : start d m hj < s.length) (dense : s.length*s.length ≤ d*t.length)
    (gr : Ground r s t) :
    ∃ step W l, Nonempty (Family s t r a b c step W l (m+1) (fee d m hj)) := by
  have pop : 0 < s.length := by omega
  obtain ⟨l,sub,many,code,un⟩ := h.trim sn nd pop dense gr
  let A := tidy (s.map a)
  let B := tidy (s.map b)
  let C := tidy (s.map c)
  let P (x y : G) := ∃ e ∈ l, a (r.A e) = x ∧ b (r.B e) = y
  have support : ∀ x ∈ A, ∀ y ∈ B, P x y → x+y ∈ C := by
    rintro _ _ _ _ ⟨e,he,rfl,rfl⟩
    have i := sub.subset he
    rw [h.col _ i]
    exact inTidy (gr _ i).2.2.1 c
  have cardinal : l.length ≤ mass A B P := by
    rw [table]
    apply charge (f:=fun e => (a (r.A e),b (r.B e))) (sub.nodup nd)
    · intro e he
      obtain ⟨u,v,_⟩ := gr _ (sub.subset he)
      exact selected.mpr ⟨mem_box.mpr ⟨inTidy u a,inTidy v b⟩,e,he,rfl,rfl⟩
    exact fun _ he _ hf eq => un _ he _ hf (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have inc (u : Nat) (p : 0 < u) : 0 < shade u :=
    Nat.mul_pos (by omega) (by omega)
  obtain ⟨step,W,nz,clean,size,cells⟩ := gridFromDensity (d:=shade (shade d)) (m:=m)
    (n:=s.length) (A:=A) (B:=B) (C:=C) (P:=P)
    hj (clean _) (clean _) (avail a) (avail b) (avail c) (inc _ (inc _ pd))
    support (Nat.le_trans many (Nat.mul_le_mul_left _ cardinal)) big
  refine ⟨step,W,l,⟨sub,nz,clean,size,code,?_⟩⟩
  intro z hz
  have legal : ∀ i j : Nat, ∃ e, i ≤ m → j ≤ m →
      e ∈ l ∧ a (r.A e) = z.1+i • step ∧ b (r.B e) = z.2+j • step := by
    intro i j
    by_cases ok : i ≤ m ∧ j ≤ m
    · obtain ⟨e,he,x,y⟩ := cells z hz i j ok.1 ok.2
      exact ⟨e,fun _ _ => ⟨he,x,y⟩⟩
    obtain ⟨e,_⟩ := cells z hz 0 0 (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨e,fun p q => False.elim (ok ⟨p,q⟩)⟩
  let node := fun i j => Classical.choose (legal i j)
  have spec := fun i j (hi : i < m+1) (hj : j < m+1) =>
    Classical.choose_spec (legal i j) (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)
  exact ⟨node,fun i j u v => (spec i j u v).1,
    fun i j u v => (spec i j u v).2.1,fun i j u v => (spec i j u v).2.2⟩

end
end Array101.Abel

#print axioms Array101.Abel.Weak.blocks
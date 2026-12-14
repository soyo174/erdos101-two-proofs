import ApertureStamp101
/- Two banks of pair labels. Labels from the two roles inside a bank are
kept distinct, even if they represent the same physical point. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

def part (s : List V) (p : V → Prop) := s.filter (fun x => decide (p x))

@[simp] theorem mem {s : List V} {p : V → Prop} {v : V} :
    v ∈ part s p ↔ v ∈ s ∧ p v := by simp [part]

theorem sub (s : List V) (p : V → Prop) : part s p ⊆ s :=
  fun _ h => (mem.mp h).1

theorem balance (s : List V) (p : V → Prop) :
    (part s p).length + (part s fun x => ¬p x).length = s.length := by
  induction s with
  | nil => simp [part]
  | cons i s ih =>
    unfold part at *
    by_cases h : p i <;> simp [h] at * <;> omega

theorem cell {s : List V} {p : V → Prop} (n : s.Nodup) : (part s p).Nodup := n.filter _

theorem fit {S : List V} {T : List E} {f : V → E}
    (nd : S.Nodup) (cover : ∀ i ∈ S, f i ∈ T)
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) : S.length ≤ T.length := by
  have n : (S.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {i j} hi hj ne same => ne (inj i hi j hj same)) nd)
  have c : S.map f ⊆ T := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact cover _ hj
  simpa using n.length_le_of_subset c

theorem prod_len (s : List V) (t : List E) :
    (pairs s t).length = s.length*t.length := by
  induction s with
  | nil => simp [pairs]
  | cons i s ih => simp [pairs] at *; rw [ih]; grind

structure Bank (V : Type v) (E : Type w) where
  a : E → V
  b : E → V
  head : V → Prop

def At (r : Bank V E) (e : E) (i : V) := r.a e = i ∨ r.b e = i

structure Live (r : Bank V E) (s : List V) (t : List E) : Prop where
  nd : s.Nodup
  row : ∀ e ∈ t, r.a e ∈ s ∧ r.b e ∈ s ∧ r.head (r.a e) ∧ ¬ r.head (r.b e)
  unique : ∀ e ∈ t, ∀ f ∈ t, r.a e = r.a f → r.b e = r.b f → e = f

def deg (r : Bank V E) (t : List E) (i : V) := part t (fun e => At r e i)

variable {r w : Bank V E} {s u : List V} {t z : List E} {p : E → Prop}

theorem Live.thin (h : Live r s t) (hz : z ⊆ t) : Live r s z :=
  ⟨h.nd,fun _ a => h.row _ (hz a),fun _ a _ b => h.unique _ (hz a) _ (hz b)⟩

theorem Live.area (h : Live r s t) (n : t.Nodup) : t.length ≤ s.length*s.length := by
  rw [← prod_len]
  refine fit (f:=fun e => (r.a e,r.b e)) n (fun e he =>
    pair_in (h.row e he).1 (h.row e he).2.1) ?_
  intro e he f hf eq
  exact h.unique e he f hf (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

theorem Live.partner (h : Live r s t) (n : t.Nodup) {i : V} :
    (deg r t i).length ≤ s.length := by
  by_cases hi : r.head i
  · have left (e) (he : e ∈ deg r t i) : r.a e = i := by
      obtain ⟨e',ea|eb⟩ := mem.mp he
      · exact ea
      · exact ((h.row _ e').2.2.2 (eb.symm ▸ hi)).elim
    exact fit (f:=r.b) (cell n) (fun _ m => (h.row _ (mem.mp m).1).2.1)
      (fun _ e _ f => h.unique _ (mem.mp e).1 _ (mem.mp f).1
        ((left _ e).trans (left _ f).symm))
  · have right (e) (he : e ∈ deg r t i) : r.b e = i := by
      obtain ⟨e',ea|eb⟩ := mem.mp he
      · exact (hi (ea ▸ (h.row _ e').2.2.1)).elim
      · exact eb
    exact fit (f:=r.a) (cell n) (fun _ m => (h.row _ (mem.mp m).1).1)
      (fun _ e _ f x => h.unique _ (mem.mp e).1 _ (mem.mp f).1 x
        ((right _ e).trans (right _ f).symm))

theorem Live.cut (h : Live r s t) {l : V → Prop} (hz : z ⊆ t)
    (keep : ∀ e ∈ z, ∀ i, At r e i → l i) : Live r (part s l) z := by
  refine ⟨cell h.nd,?_,(h.thin hz).unique⟩
  intro e he
  obtain ⟨a,b,c,d⟩ := h.row e (hz he)
  exact ⟨mem.mpr ⟨a,keep e he _ (.inl rfl)⟩,mem.mpr ⟨b,keep e he _ (.inr rfl)⟩,c,d⟩

structure Net (r w : Bank V E) (s u : List V) (t : List E) : Prop where
  left : Live r s t
  right : Live w u t
  nd : t.Nodup

theorem Net.flip (h : Net r w s u t) : Net w r u s t := ⟨h.right,h.left,h.nd⟩

theorem Net.erase (h : Net r w s u t) (i : V) :
    Net r w (part s (fun j => j ≠ i)) u (part t (fun e => ¬At r e i)) := by
  refine ⟨h.left.cut (sub _ _) ?_,h.right.thin (sub _ _),cell h.nd⟩
  intro e he j atj eq
  subst j; exact (mem.mp he).2 atj

end
end Aperture101.Net

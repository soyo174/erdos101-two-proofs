import ApertureNet101
/- A gap in one projection imposes opposite threshold orders on the other
bank. The low and high subfamilies both pay an exact rank-deletion toll. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}
variable {r w : Bank V E} {s u : List V} {t z : List E}
variable {D K C Q b R n k : Nat}

def Toll (w : Bank V E) (B : List V) (t₀ : List E) (p : V → Prop) :=
  ∀ e ∈ t₀, ∀ i, At w e i → i ∈ B → p i → w.a e ∈ B ∧ w.b e ∈ B

structure Split (r w : Bank V E) (u : List V) (t : List E) (P : E → Prop) : Prop where
  lo : ∃ e ∈ t, P e
  hi : ∃ e ∈ t, ¬ P e
  sep : ∀ e ∈ t, P e → ∀ f ∈ t, ¬ P f → ∀ i, At r e i → ¬At r f i
  order : ∀ k ≤ u.length, ∃ B : List V, B.Nodup ∧ B ⊆ u ∧ B.length = k ∧
    Toll w B (part t P) w.head ∧ Toll w B (part t (fun e => ¬ P e)) (fun i => ¬w.head i)

theorem rank {L : Type u} [LE L] [LT L] [Std.IsLinearOrder L] [Std.LawfulOrderLT L]
    (f : V → L) (nd : u.Nodup) (h : k ≤ u.length) :
    ∃ B : List V, B.Nodup ∧ B ⊆ u ∧ B.length = k ∧
      ∀ i ∈ B, ∀ j ∈ u, f j < f i → j ∈ B := by
  let rel := fun i j => decide (f i ≤ f j)
  have a : ∀ i j k, rel i j = true → rel j k = true → rel i k = true := by
    intro i j k
    simp only [rel,decide_eq_true_eq]; grind
  have b : ∀ i j, (rel i j || rel j i) = true := by
    intro i j
    simp only [rel,Bool.or_eq_true,decide_eq_true_eq]; grind
  have sorted := List.pairwise_mergeSort a b u
  have perm := List.mergeSort_perm u rel
  let v := u.mergeSort rel
  have len : k ≤ v.length := perm.length_eq.symm ▸ h
  refine ⟨v.take k,(perm.symm.nodup nd).sublist (List.take_sublist _ _),
    fun i hi => perm.mem_iff.mp ((List.take_sublist _ _).subset hi),
    List.length_take_of_le len,?_⟩
  intro i hi j hj lt'
  have st : List.Pairwise (fun a b => rel a b = true) (v.take k ++ v.drop k) := by
    rw [List.take_append_drop]; exact sorted
  have mem' : j ∈ v.take k ++ v.drop k := by
    rw [List.take_append_drop]; exact perm.mem_iff.mpr hj
  rcases List.mem_append.mp mem' with v1|v2
  · exact v1
  · have le' : f i ≤ f j := of_decide_eq_true ((List.pairwise_append.mp st).2.2 i hi j v2)
    grind

theorem rank_toll {L : Type u} [LE L] [LT L] [Std.IsLinearOrder L] [Std.LawfulOrderLT L]
    {P : E → Prop} (wok : Live w u t) (f : V → L)
    (lo : ∀ e ∈ t, P e → f (w.b e) < f (w.a e))
    (hi : ∀ e ∈ t, ¬P e → f (w.a e) < f (w.b e))
    (k : Nat) (h : k ≤ u.length) :
    ∃ B : List V, B.Nodup ∧ B ⊆ u ∧ B.length = k ∧
      Toll w B (part t P) w.head ∧ Toll w B (part t (fun e => ¬P e)) (fun i => ¬w.head i) := by
  obtain ⟨B,nd,sub',len,early⟩ := rank f wok.nd h
  refine ⟨B,nd,sub',len,?_,?_⟩
  · intro e he i m bi mark
    obtain ⟨t',p⟩ := mem.mp he
    obtain ⟨_,b,_,ng⟩ := wok.row e t'
    rcases m with m|m
    · subst i; exact ⟨bi,early _ bi _ b (lo e t' p)⟩
    · subst i; exact (ng mark).elim
  · intro e he i m bi mark
    obtain ⟨t',p⟩ := mem.mp he
    obtain ⟨a,_,ag,_⟩ := wok.row e t'
    rcases m with m|m
    · subst i; exact (mark ag).elim
    · subst i; exact ⟨early _ bi _ a (hi e t' p),bi⟩

def Limit (r w : Bank V E) (t : List E) (Q b R : Nat) :=
  ∀ (s u : List V) (z : List E), z ⊆ t → Net r w s u z →
     Q*z.length ≤ b*s.length*u.length + R

theorem Limit.flip (h : Limit r w t Q b R) : Limit w r t Q b R := by
  intro x y z sub net
  have := h y x z sub net.flip
  grind

theorem part_ext {p q : V → Prop} {A B : List V} (nd : A.Nodup) (nd' : B.Nodup)
    (h : ∀ i, (i ∈ A ∧ p i) ↔ (i ∈ B ∧ q i)) : (part A p).length = (part B q).length := by
  have eq i : i ∈ part A p ↔ i ∈ part B q := by simp only [mem,h]
  exact Nat.le_antisymm ((cell nd).length_le_of_subset (fun _ m => (eq _).mp m))
    ((cell nd').length_le_of_subset (fun _ m => (eq _).mpr m))

theorem pay {B : List V} {p : V → Prop} (net : Net r w s u z) (st : z ⊆ t)
    (bn : B.Nodup) (bu : B ⊆ u) (toll : Toll w B z p)
    (ind : Limit r w t Q b R) :
    Q*z.length + b*s.length*(part B p).length ≤
      b*s.length*u.length + R + Q*(B.length*B.length) := by
  let cut := fun i => i ∈ B ∧ p i
  let drop := fun e => ∃ i, At w e i ∧ cut i
  have loss : (part z drop).length ≤ B.length*B.length := by
    have inside (e) (he : e ∈ part z drop) : w.a e ∈ B ∧ w.b e ∈ B := by
      obtain ⟨m,i,hi,bi,pi⟩ := mem.mp he
      exact toll _ m i hi bi pi
    have q : Live w B (part z drop) := by
      refine ⟨bn,?_,(net.right.thin (sub z drop)).unique⟩
      intro e he
      exact ⟨(inside _ he).1,(inside _ he).2,(net.right.row e (mem.mp he).1).2.2⟩
    exact q.area (cell net.nd)
  have good : Net r w s (part u (fun i => ¬cut i)) (part z (fun e => ¬drop e)) := by
    refine ⟨net.left.thin (sub _ _),net.right.cut (sub _ _) ?_,cell net.nd⟩
    intro e he i m c
    exact (mem.mp he).2 ⟨i,m,c⟩
  have bound := ind _ _ _ (fun _ m => st (mem.mp m).1) good
  have q := Nat.mul_le_mul_left Q loss
  have bal := congrArg (fun l => Q*l) (balance z drop)
  have act : (part u cut).length = (part B p).length := by
    apply part_ext net.right.nd bn
    intro i
    exact ⟨fun v => v.2,fun v => ⟨bu v.1,v⟩⟩
  have r0 := balance u cut
  rw [act] at r0
  have paid := congrArg (fun l => b*s.length*l) r0
  simp only [Nat.mul_add] at bal paid
  omega

def Heavy (r : Bank V E) (s : List V) (t : List E) (K n : Nat) :=
  ∀ i ∈ s, n ≤ K*(deg r t i).length

theorem heavy_size (h : Heavy r s t K n) (live : Live r s t) (nd : t.Nodup)
    (ne : ∃ e, e ∈ t) : n ≤ K*s.length := by
  obtain ⟨e,he⟩ := ne
  exact Nat.le_trans (h _ (live.row _ he).1) (Nat.mul_le_mul_left _ (live.partner nd))

theorem components {P : E → Prop} (net : Net r w s u t) (h : Split r w u t P)
    (heavy : Heavy r s t K n) :
    ∃ A B : List V, A.length + B.length = s.length ∧
      n ≤ K*A.length ∧ n ≤ K*B.length ∧
      Net r w A u (part t P) ∧ Net r w B u (part t (fun e => ¬P e)) := by
  let own := fun i => ∃ e ∈ t, P e ∧ At r e i
  have L : Net r w (part s own) u (part t P) := by
    refine ⟨net.left.cut (sub _ _) ?_,net.right.thin (sub _ _),cell net.nd⟩
    intro e he i at'
    exact ⟨e,(mem.mp he).1,(mem.mp he).2,at'⟩
  have H : Net r w (part s (fun i => ¬own i)) u (part t (fun e => ¬P e)) := by
    refine ⟨net.left.cut (sub _ _) ?_,net.right.thin (sub _ _),cell net.nd⟩
    intro e he i at' k
    obtain ⟨j,hj,pj,m⟩ := k
    exact h.sep j hj pj e (mem.mp he).1 (mem.mp he).2 i m at'
  refine ⟨_,_,balance s own,?_,?_,L,H⟩
  · obtain ⟨e,he,pe⟩ := h.lo
    have l : deg r t (r.a e) ⊆ deg r (part t P) (r.a e) := by
      intro j hj
      obtain ⟨jt,ja⟩ := mem.mp hj
      have jp : P j := Classical.byContradiction
        (fun jn => h.sep e he pe j jt jn _ (.inl rfl) ja)
      exact mem.mpr ⟨mem.mpr ⟨jt,jp⟩,ja⟩
    have le := (cell (p:=fun j => At r j (r.a e)) net.nd).length_le_of_subset l
    exact Nat.le_trans (heavy _ (net.left.row e he).1)
      (Nat.mul_le_mul_left K (Nat.le_trans le (L.left.partner L.nd)))
  · obtain ⟨e,he,pe⟩ := h.hi
    have l : deg r t (r.a e) ⊆ deg r (part t (fun j => ¬P j)) (r.a e) := by
      intro j hj
      obtain ⟨jt,ja⟩ := mem.mp hj
      have jp : ¬ P j := fun pj => h.sep j jt pj e he pe _ ja (.inl rfl)
      exact mem.mpr ⟨mem.mpr ⟨jt,jp⟩,ja⟩
    have le := (cell (p:=fun j => At r j (r.a e)) net.nd).length_le_of_subset l
    exact Nat.le_trans (heavy _ (net.left.row e he).1)
      (Nat.mul_le_mul_left K (Nat.le_trans le (H.left.partner H.nd)))

theorem rank_charge {P : E → Prop} (net : Net r w s u t) (h : Split r w u t P)
    (heavy : Heavy r s t K n) (ind : Limit r w t Q (b+1) R)
    (kh : k ≤ u.length)
    (rich : ∀ j : Nat, n ≤ K*j → 4*Q*k ≤ (b+1)*j) :
    Q*t.length + 2*Q*k*k ≤ (b+1)*s.length*u.length + 2*R := by
  obtain ⟨A,A',sizes,big,big',low,high⟩ := components net h heavy
  obtain ⟨B,bn,bu,bk,p,q⟩ := h.order k kh
  have a := pay low (sub _ _) bn bu p ind
  have d := pay high (sub _ _) bn bu q ind
  have a' := Nat.mul_le_mul_right (part B w.head).length (rich _ big)
  have d' := Nat.mul_le_mul_right (part B (fun i => ¬w.head i)).length (rich _ big')
  have size := congrArg (fun j => (b+1)*j*u.length) sizes
  have price := congrArg (fun j => 4*Q*k*j) (balance B w.head)
  have total := congrArg (fun j => Q*j) (balance t P)
  simp only [bk,Nat.mul_add,Nat.add_mul] at a d a' d' size price total ⊢
  grind

end
end Aperture101.Net

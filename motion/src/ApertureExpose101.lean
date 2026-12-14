import ApertureBucket101
/- Horizontal extraction from genuine real-valued line data. Uses no
Quiet or compactness input and deliberately makes no claim about them. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
variable {s : List V} {t u : List E} {x y : V → F} {g a : E → F} {q : Quad V}
variable {r : E → Quad V} {e : E} {p R T H : F} {D : Nat}


structure Source (s : List V) (t : List E) (x y : V → F) (g a : E → F) : Prop where
  sn : s.Nodup
  tn : t.Nodup
  dl : DistinctLines t g a
  clear : Clear s x y
  rows : ∀ e ∈ t, FourOn s x y g a e

structure Shown (s : List V) (t : List E) (x y : V → F)
    (g a : E → F) (r : E → Quad V) : Prop where
  sn : s.Nodup
  tn : t.Nodup
  dl : DistinctLines t g a
  clear : Clear s x y
  marks : ∀ e ∈ t, (r e).list.Nodup ∧ ∀ i ∈ (r e).list, i ∈ s ∧ y i = g e*x i+a e

theorem Source.settle (src : Source s t x y g a) (sp : 0 < s.length) :
    ∃ r : E → Quad V, Scene s t x y g a r := by
  let v := s.head (by intro q; simp [q] at sp)
  have pick (e : E) : ∃ q : Quad V, e ∈ t → Chosen s x y g a e q := by
    by_cases he : e ∈ t
    · obtain ⟨q,hq⟩ := (src.rows _ he).closest
      exact ⟨q, fun _ => hq⟩
    · exact ⟨⟨v,v,v,v⟩,fun m => absurd m he⟩
  exact ⟨fun e => (pick e).choose,src.sn,sp,src.tn,src.dl,fun e => (pick e).choose_spec⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.traces (h : Shown s t x y g a r) (he : e ∈ t) (i : V) :
    i ∈ (r e).list ↔ i ∈ s ∧ y i = g e*x i+a e := by
  obtain ⟨nd,att⟩ := h.marks _ he
  refine ⟨att i,?_⟩
  intro m
  apply Classical.byContradiction;intro no
  have q : (i::(r e).list).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have b : i::(r e).list ⊆ part s (On x y (g e,a e)) := by
    intro j hj
    apply mem.mpr
    rcases List.mem_cons.mp hj with rfl|v
    · exact m
    · exact att _ v
  have d : 5 ≤ 4 := Nat.le_trans (q.length_le_of_subset b) (h.clear.2 _)
  omega

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.source (h : Shown s t x y g a r) : Source s t x y g a := by
  refine ⟨h.sn,h.tn,h.dl,h.clear,?_⟩
  intro e he
  obtain ⟨nd,m⟩ := h.marks _ he
  exact ⟨(r e).list,nd,rfl,m,fun _ i _ j n eq =>
    n (h.clear.1 _ (m _ i).1 _ (m _ j).1 eq)⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.unique (h : Shown s t x y g a r) {f : E} (he : e ∈ t) (hf : f ∈ t)
    {i j : V} (ie : i ∈ (r e).list) (je : j ∈ (r e).list)
    (fi : i ∈ (r f).list) (fj : j ∈ (r f).list) (ne : i ≠ j) : e = f := by
  have l := (h.marks _ he).2
  have m := (h.marks _ hf).2
  exact h.dl.meet he hf (show x i ≠ x j from fun z => ne (h.clear.1 _ (l _ ie).1 _ (l _ je).1 z))
    ((l _ ie).2.symm.trans (m _ fi).2) ((l _ je).2.symm.trans (m _ fj).2)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.flat (h : Shown s t x y g a r) : Ground (toRow r) s t ∧ Flat (toRow r) t x y := by
  have f (e) (he : e ∈ t) := (h.marks _ he).2
  constructor
  · intro e he
    exact ⟨(f _ he (r e).P (by simp [Quad.list])).1,(f _ he (r e).Q (by simp [Quad.list])).1,
      (f _ he (r e).R (by simp [Quad.list])).1,(f _ he (r e).U (by simp [Quad.list])).1⟩
  intro e he
  have p : On x y (g e,a e) (r e).P := (f _ he _ (by simp [Quad.list])).2
  have q : On x y (g e,a e) (r e).Q := (f _ he _ (by simp [Quad.list])).2
  have k : On x y (g e,a e) (r e).R := (f _ he _ (by simp [Quad.list])).2
  have u : On x y (g e,a e) (r e).U := (f _ he _ (by simp [Quad.list])).2
  exact ⟨Cross.of_on p q k,Cross.of_on p q u⟩

theorem Frame (h : Scene s t x y g a r) (c : Clear s x y) {o : F} {J : Nat}
    (jp : 1 ≤ J) (rp : 0 < R) (sg : o=1 ∨ o= -1)
    (cor : ∀ e ∈ t, Corridor x (J:F) p R o (r e)) :
    ∃ (l : List V) (u : List E) (w : E → Quad V) (X Y : V → F) (G A : E → F),
      l ⊆ s ∧ u ⊆ t ∧ t.length ≤ fee (12*J)*u.length ∧
      Shown s u x y g a w ∧ Shown l u X Y G A w ∧ Gap (toRow w) u X ∧
      ∀ i ∈ l, Box ((12*J:Nat):F) (X i) := by
  let X := xW (J:F) R p o x
  let Y := yW (J:F) R p o x y
  let G := fun e => (forward (J:F) R p o (g e,a e)).1
  let A := fun e => (forward (J:F) R p o (g e,a e)).2
  let ok := fun i => -((J:F)*R) ≤ input (x i) p o
  let l := part s ok
  have j : 1 ≤ (J:F) := cast1 jp
  have fr (e) (he : e ∈ t) := mark_lift (h.marks _ he) (cor _ he) j rp sg
  have bx (i) (hi : ok i) : Box ((12*J:Nat):F) (X i) := by
    have id : ((12*J:Nat):F) = 12*(J:F) := by grind
    rw [id]; exact (form j rp hi).2.2
  obtain ⟨u,w,ut,un,ct,perm,gap⟩ := across (x:=X) r h.tn (fun _ e => (h.marks _ e).nd)
    (fun _ e => (fr _ e).2) (fun _ e _ i => bx _ ((fr _ e).1 _ i))
  have old : Shown s u x y g a w := by
    refine ⟨h.sn,un,h.dl.sub ut,c,?_⟩
    intro e he
    have mk := h.marks _ (ut he)
    have pr := perm _ he
    exact ⟨pr.symm.nodup mk.nd,fun _ hi => mk.on _ (pr.mem_iff.mp hi)⟩
  have dl : DistinctLines u G A := by
    intro e he f hf ae ge
    have eq : forward (J:F) R p o (g e,a e) = forward (J:F) R p o (g f,a f) := Prod.ext ge ae
    have v := congrArg (backward (J:F) R p o) eq
    rw [inverse j rp sg, inverse j rp sg] at v
    exact old.dl _ he _ hf (Prod.mk.inj v).2 (Prod.mk.inj v).1
  refine ⟨l,u,w,X,Y,G,A,sub s _,ut,ct,old,?_,gap,fun _ v => bx _ (mem.mp v).2⟩
  have clear : Clear l X Y := c.warped j rp sg (sub _ _) (cell h.sn) (fun _ i => (mem.mp i).2)
  refine ⟨cell h.sn,un,dl,clear,?_⟩
  intro e he
  obtain ⟨nd,att⟩ := old.marks _ he
  refine ⟨nd,?_⟩
  intro i hi
  have hi' := (perm _ he).mem_iff.mp hi
  have ip := (fr _ (ut he)).1 _ hi'
  exact ⟨mem.mpr ⟨(att _ hi).1,ip⟩, (on_front j rp sg ip (g e,a e)).mpr (att _ hi).2⟩

/-- The inverse density, aperture bound and threshold are chosen before
any instance. The same retained rows lie on their original lines, with the
same exact attendance sets, and also in the separated chart. -/
theorem expose (D : Nat) (hp : 0 < D) :
    ∃ B A N : Nat, 0 < B ∧ 0 < A ∧
      ∀ {s : List V} {t : List E} {x y : V → F} {g a : E → F},
        Source s t x y g a → N < s.length → s.length*s.length ≤ D*t.length →
        ∃ (l : List V) (u : List E) (w : E → Quad V) (X Y : V → F) (G A' : E → F),
          l ⊆ s ∧ u ⊆ t ∧ s.length*s.length ≤ B*u.length ∧
          Shown s u x y g a w ∧ Shown l u X Y G A' w ∧ Gap (toRow w) u X ∧
          ∀ i ∈ l, Box (A:F) (X i) := by
  obtain ⟨J,N,jp,step⟩ := corridor (F:=F) (V:=V) (E:=E) D hp
  have hD : 0 < toll D := Nat.mul_pos (by decide) (loss.pos (loss.pos (by omega)))
  let A := 12*J
  have b : 0 < fee A := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨toll D*fee A,A,N,Nat.mul_pos hD b,Nat.mul_pos (by decide) jp,?_⟩
  intro s t x y g a src sz den
  obtain ⟨r,h⟩ := src.settle (by omega)
  obtain ⟨p,R,o,z,rp,sg,zt,m,charge,cor⟩ := step h sz den
  obtain ⟨l,u,w,X,Y,G,C,ls,uz,bound,old,new,gap,cap⟩ := Frame m src.clear jp rp sg cor
  have rate := Nat.le_trans charge (Nat.mul_le_mul_left _ bound)
  rw [← Nat.mul_assoc] at rate
  exact ⟨l,u,w,X,Y,G,C,ls,fun _ i => zt (uz i),rate,old,new,gap,cap⟩

end
end Aperture101.Net

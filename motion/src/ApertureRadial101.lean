import ApertureFan101
/- Deterministic distinct partners: for each pencil-row use one other core label
   per mark, disjoint from the already activated label. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}
variable {W C : List V} {G J m k : Nat} {U : Nat → List (Quad V)}
open CapAD101 (mass tick mass_mono mass_const)

theorem Core.other (core : Core P C) (he : e∈P) (ne : CapAD101.proper e)
    (i j : V) : ∃p∈C, attends e p ∧ i≠p ∧ j≠p := by
  simp only [CapAD101.proper,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    _root_.not_or,List.nodup_nil,and_true] at ne
  have one := core e he
  have ab := one e.a e.b (.inl rfl) (.inr (.inl rfl)) ne.1.1
  have ac := one e.a e.c (.inl rfl) (.inr (.inr (.inl rfl))) ne.1.2.1
  have ad := one e.a e.d (.inl rfl) (.inr (.inr (.inr rfl))) ne.1.2.2
  have bc := one e.b e.c (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) ne.2.1.1
  have bd := one e.b e.d (.inr (.inl rfl)) (.inr (.inr (.inr rfl))) ne.2.1.2
  have cd := one e.c e.d (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) ne.2.2.1
  apply Classical.byContradiction
  intro none
  have bad (p : V) (h : attends e p) : p∈C → i=p ∨ j=p := by
    intro hp
    apply Classical.byContradiction;intro m
    exact none ⟨p,hp,h,fun a=>m (.inl a),fun a=>m (.inr a)⟩
  have a := bad e.a (.inl rfl)
  have b := bad e.b (.inr (.inl rfl))
  have c := bad e.c (.inr (.inr (.inl rfl)))
  have d := bad e.d (.inr (.inr (.inr rfl)))
  grind

theorem Core.pair (core : Core P C) (he : e∈P) (ne : CapAD101.proper e) :
    ∃p:V×V, p.1∈C ∧ p.2∈C ∧ attends e p.1 ∧ attends e p.2 ∧ p.1≠p.2 := by
  obtain ⟨a,ha,v,_⟩ := core.other he ne e.a e.a
  obtain ⟨b,hb,w,k,_⟩ := core.other he ne a a
  exact ⟨(a,b),ha,hb,v,w,k⟩

theorem Core.packed (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (sub : P⊆t) (nd : P.Nodup) (core : Core P C) :
    P.length ≤ C.length*C.length := by
  let w (e : Quad V) := if h : e∈P then (core.pair h (g.g.properE _ (sub h))).choose else (e.a,e.b)
  have contact (e : Quad V) (he : e∈P) : (w e).1∈C ∧ (w e).2∈C ∧
      attends e (w e).1 ∧ attends e (w e).2 ∧ (w e).1≠(w e).2 := by
    unfold w;rw [dif_pos he];exact (core.pair he (g.g.properE _ (sub he))).choose_spec
  rw [←Net.prod_len]
  refine Net.fit (f:=w) nd ?_ ?_
  · intro e he;exact pair_in (contact _ he).1 (contact _ he).2.1
  · intro e he f hf eq
    obtain ⟨_,_,a,b,c⟩ := contact _ he
    have k := contact _ hf
    rw [←eq] at k
    exact two_labels g sh sep (sub he) (sub hf) a k.2.2.1 b k.2.2.2.1 c

def Companion (C W : List V) (i : V) (e : Quad V) (j : V) :=
  j∈C ∧ attends e j ∧ i≠j ∧ ∃ a∈W, attends e a ∧ a≠j

def mate (C W : List V) (i : V) (e : Quad V) :=
  if h : ∃ j, Companion C W i e j then h.choose else i

theorem companion (core : Core P C) (he : e∈P) (ne : CapAD101.proper e)
    (w : Hit W e) (i : V) : Companion C W i e (mate C W i e) := by
  obtain ⟨a,ha,v⟩ := w
  obtain ⟨p,hp,u,b,c⟩ := core.other he ne i a
  have m : ∃ j, Companion C W i e j := ⟨p,hp,u,b,a,ha,v,c⟩
  unfold mate;rw [dif_pos m];exact m.choose_spec

def spoke (C W : List V) (P : List (Quad V)) (i j : V) :=
  ∃e∈pencil P i, mate C W i e=j

theorem spoke_count (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) (sub : P⊆t) (nd : P.Nodup)
    (core : Core P C) (hit : ∀e∈P, Hit W e) (i : V) :
    (pencil P i).length ≤ (Net.part C (spoke C W P i)).length := by
  have ok e (he : e∈pencil P i) := companion core (Net.mem.mp he).1
    (g.g.properE _ (sub (Net.mem.mp he).1)) (hit _ (Net.mem.mp he).1) i
  refine Net.fit (f:=mate C W i) (Net.cell nd) ?_ ?_
  · intro e he;exact Net.mem.mpr ⟨(ok e he).1,e,he,rfl⟩
  · intro e he f hf eq
    obtain ⟨_,a,b,_⟩ := ok e he
    have q := (ok _ hf).2.1
    rw [←eq] at q
    exact two_labels g sh sep (sub (Net.mem.mp he).1) (sub (Net.mem.mp hf).1)
      (Net.mem.mp he).2 (Net.mem.mp hf).2 a q b


def Ready (t : List (Quad V)) (W : List V) (i : V) :=
  ∃ e∈pencil t i, ∃ f∈pencil t i, e≠f ∧
     ∀h, h=e ∨ h=f → ∃ a∈W, ∃ b∈W, a≠b ∧ attends h a ∧ attends h b

theorem ready (sub : P⊆t) (core : Core P C) (prop : ∀e∈P, CapAD101.proper e)
    (hit : ∀e∈P, Hit W e) {l : List V} (ld : l.Nodup)
    (rich : 2≤(Net.part l (spoke C W P i)).length) : Ready t (W++l) i := by
  obtain ⟨a,ha,b,hb,d⟩ := Trace.two_mem rich (Net.cell ld)
  obtain ⟨u,e,he,eq⟩ := Net.mem.mp ha
  obtain ⟨v,f,hf,same⟩ := Net.mem.mp hb
  have direct (h) (hh : h∈pencil P i) (m : mate C W i h∈l) :
      ∃a∈W++l,∃b∈W++l,a≠b ∧ attends h a ∧ attends h b := by
    have hP := (Net.mem.mp hh).1
    obtain ⟨_,use,_,g,mg,z,w⟩ := companion core hP (prop _ hP) (hit _ hP) i
    exact ⟨g,List.mem_append.mpr (.inl mg),_,List.mem_append.mpr (.inr m),w,z,use⟩
  have incl : pencil P i ⊆ pencil t i := by
    intro h hh;exact Net.mem.mpr ⟨sub (Net.mem.mp hh).1,(Net.mem.mp hh).2⟩
  refine ⟨e,incl he,f,incl hf,by grind,?_⟩
  rintro h (rfl|rfl)
  · exact direct _ he (by rwa [eq])
  · exact direct _ hf (by rwa [same])

end
end Aperture101.Radar

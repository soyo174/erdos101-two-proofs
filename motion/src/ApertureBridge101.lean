import ApertureExpose101
import ApertureRawDefs101
/- Swap the preceding import for Geometry101 in the full Mathlib project.
The standalone verification file contains the verbatim CapChart–CapSupply prefix. -/
namespace Aperture101.Net
open Lean.Grind Classical CapPlane101 CapRecords101 CapSupply101
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1000000
variable {F V E : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
variable {s : List V} {t : List E} {x y : V → F} {L : E → ParamLine F} {g a : E → F} {r : E → Quad V}

theorem input_chart (h : Raw s t L x y) (p : 0 < s.length) :
    ∃ (X : V → F) (G A : E → F), Source s t X y G A ∧
    ∀ e ∈ t, ∀ i, Through (L e) (x i) (y i) ↔ y i = G e*X i + A e := by
  obtain ⟨τ,sep⟩ := project s y x
  let X := shear x y τ
  have inj (i) (hi : i ∈ s) (j) (hj : j ∈ s) (eq : X i = X j) : i=j := by
    change x i+τ*y i = x j+τ*y j at eq
    obtain ⟨y',x'⟩ := sep i hi j hj (by grind)
    exact h.distinct _ hi _ hj x' y'
  obtain ⟨w,ord⟩ := h.array p
  let l := fun e => (L e).equation
  have ok (e : E) (he : e ∈ t) : (l e).B-(l e).A*τ ≠ 0 := by
    intro bad
    have ha : (l e).A ≠ 0 := by have := (l e).proper;grind
    obtain ⟨m,a⟩ := (ord.hit he).mp (show (w e).Uses (w e).a from .inl rfl)
    obtain ⟨n,b⟩ := (ord.hit he).mp (show (w e).Uses (w e).b from .inr (.inl rfl))
    apply (ord.distinct h.vertices he).1
    apply inj _ m _ n
    have prod : (l e).A*(X (w e).a-X (w e).b) = 0 := by
      unfold CapPlane101.On at a b
      unfold X shear l at *
      grind
    grind
  let k := fun e => graph (l e) τ
  have eqn (e) (he : e ∈ t) (i : V) :
      Through (L e) (x i) (y i) ↔ y i = (k e).1*X i+(k e).2 :=
    graph_equiv (L e) (ok e he) _ _
  refine ⟨X,fun e => (k e).1,fun e => (k e).2,⟨h.vertices,h.ids,?_,⟨inj,?_⟩,?_⟩,eqn⟩
  · intro e he f hf a' g'
    have eq : k e = k f := Prod.ext g' a'
    apply h.lines e he f hf
    intro u v
    rw [graph_equiv (L e) (ok e he),graph_equiv (L f) (ok f hf)]
    unfold k l at eq
    rw [eq]
  · intro v
    obtain ⟨B,lb,all⟩ := (parametric_noFive h.cap).shear_cap τ v.1 v.2
    exact Nat.le_trans ((cell h.vertices).length_le_of_subset (show
      part s (Aperture101.On X y v) ⊆ B from fun _ hi =>
        all _ (mem.mp hi).1 (mem.mp hi).2)) lb
  · intro e he
    refine ⟨lineHits s x y (L e),?_,h.four _ he,?_,?_⟩
    · rw [lineHits_eq]
      exact h.vertices.sublist (incidents_sublist _ _ _ _)
    · intro i hi
      rw [lineHits_eq] at hi
      obtain ⟨m,on⟩ := mem_incidents.mp hi
      exact ⟨m,(on_graph x y _ (ok e he) i).mp on⟩
    · rw [lineHits_eq]
      exact fun _ hi _ hj n z => n (inj _ (mem_incidents.mp hi).1 _ (mem_incidents.mp hj).1 z)

def script (w : E → Quad V) := fun e => CapRoles101.Quad.mk
   (w e).P (w e).Q (w e).R (w e).U

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem script_use {i : V} {e : E} : (script r e).Uses i ↔ i ∈ (r e).list := by
  simp [script,Quad.list,CapRoles101.Quad.Uses]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.projection (h : Shown s t x y g a r) :
    CapProjection101.Data s t (script r) x y := by
  refine ⟨?_,h.sn,h.tn,?_,?_,?_,?_,?_⟩
  · intro m k
    exact ⟨_,h.clear.2 (m,k),fun i hi h => mem.mpr ⟨hi,h⟩⟩
  · intro e he
    have b := (h.marks e he).2
    exact ⟨(b (r e).P (by simp [Quad.list])).1,(b (r e).Q (by simp [Quad.list])).1,
      (b (r e).R (by simp [Quad.list])).1,(b (r e).U (by simp [Quad.list])).1⟩
  · intro e he
    have nd := (h.marks e he).1
    simp [Quad.list] at nd
    simp only [CapRoles101.Quad.Distinct,script]
    grind
  · intro e he f hf i j ne ie je fi fj
    exact h.unique he hf (script_use.mp ie) (script_use.mp je)
      (script_use.mp fi) (script_use.mp fj) ne
  · intro e he i j ie je eq
    have b := (h.marks e he).2
    exact h.clear.1 _ (b _ (script_use.mp ie)).1 _ (b _ (script_use.mp je)).1 eq
  · exact fun e he => ⟨g e,a e,fun _ hi => ((h.marks e he).2 _ (script_use.mp hi)).2⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.points (h : Shown s t x y g a r) : Points s x y :=
  fun _ hi _ hj eq _ => h.clear.1 _ hi _ hj eq

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Shown.area (h : Shown s t x y g a r) : t.length ≤ s.length*s.length := by
  rw [←prod_len]
  refine fit (f:=fun e => ((r e).P,(r e).Q)) h.tn (fun e he => pair_in
    (((h.marks e he).2 (r e).P (by simp [Quad.list])).1)
    (((h.marks e he).2 (r e).Q (by simp [Quad.list])).1)) ?_
  intro e he f hf eq
  have nd := (h.marks _ he).1
  have ne : (r e).P ≠ (r e).Q := by simp [Quad.list] at nd;grind
  exact h.unique he hf (by simp [Quad.list]) (by simp [Quad.list])
    (by rw [(Prod.mk.inj eq).1];simp [Quad.list])
    (by rw [(Prod.mk.inj eq).2];simp [Quad.list]) ne

/-- A uniform finite geometric extraction from the exact Original witness
in the supplied manuscript. The incidence ids are retained, not re-counted. -/
theorem original (D : Nat) (hp : 0 < D) :
    ∃ B A N : Nat, 0 < B ∧ 0 < A ∧ ∀ o : Original V E F,
    N < o.s.length → o.s.length*o.s.length ≤ D*o.lines.length →
    ∃ (l : List V) (u : List E) (w : E → Quad V) (X Y : V → F) (G C : E → F),
      l ⊆ o.s ∧ u ⊆ o.lines ∧ o.s.length*o.s.length ≤ B*u.length ∧
      u.length ≤ l.length*l.length ∧
      (∀ e ∈ u, ∀ i, (script w e).Uses i ↔ i ∈ o.s ∧ Through (o.L e) (o.x i) (o.y i)) ∧
      Shown l u X Y G C w ∧ Gap (toRow w) u X ∧ ∀ i ∈ l, Box (A:F) (X i) := by
  obtain ⟨B,A,N,b,a,run⟩ := expose (V:=V) (E:=E) (F:=F) D hp
  refine ⟨B,A,N,b,a,?_⟩
  intro o n size
  obtain ⟨x,g,k,raw,id⟩ := input_chart o.raw (by omega)
  obtain ⟨l,u,w,X,Y,G,C,vl,ml,d,old,new,gap,box⟩ := run raw n size
  refine ⟨l,u,w,X,Y,G,C,vl,ml,d,new.area,?_,new,gap,box⟩
  intro e he i
  rw [script_use,old.traces he i,id _ (ml he) i]

end
end Aperture101.Net

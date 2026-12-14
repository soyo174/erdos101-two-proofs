import PalmRatio101
import PalmMixed101
import PalmCurved101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Aperture101.Sundial
variable {a b c d e f δ ε : K}

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {S : K → Prop} {V : Type}

theorem Form.plane (A : Ultra) (cp : Supremum K) (s₀ : S 0) (s₁ : S 1)
    (h : Defined S p) (root : p.at3 x y z=0)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (pr : Principal S p x y z) (flat : p.twist x y z=0) :
    ∃ ε η U Ux Y, 0<ε ∧ 0<η ∧ η≤ε ∧
      Plane A p (x-η) (x+η) (y-ε) (y+ε) (z-η) (z+η) U Ux Y := by
  obtain ⟨q,d,n⟩ := Form.numerator s₀ s₁ h
  obtain ⟨r,rp,l⟩ := pr q d ((n _ _ _ hz).mpr flat)
  obtain ⟨s,sp,c⟩ := Form.clear cp hx hy hz
  obtain ⟨v,vp,vr,vs⟩ := small rp sp
  obtain ⟨e,g,Y,Z,w⟩ := Form.braid cp (c.small vs) root vp
  refine ⟨e,g,_,_,_,w.ep,w.np,w.ne,w.plane cp ?_⟩
  intro u t b bu bt bb f
  have te := Tube.vars bu bt bb
  exact (n u t b (w.clear .z _ _ te te).ne).mp (l _ _ _
    (bu.widen vr) (bt.widen vr) (bb.widen vr) f)

theorem interior_box (h : Box ε (a-x)) (w : ε<δ) : Interior (x-δ) (x+δ) a := by
  unfold Box at h;unfold Interior;grind

theorem Form.patch (cp : Supremum K) (law : NoCode V K) (bar : Barrier V K) (cg : Cages V K)
    (s₀ : S 0) (s₁ : S 1) (h : Defined S p) (root : p.at3 x y z=0)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (pr : Principal S p x y z) :
    ∃ δ : K, 0<δ ∧ ∀F : Palette.Task K,
      (∀u v w d, Focus F u v w d → Box δ (u-x) ∧ Box δ (v-y) ∧ Box δ (w-z) ∧ p.at3 u v w=0) →
      Separates F → Avoid V F := by
  by_cases flat : p.twist x y z=0
  · obtain ⟨ε,η,U,Ux,Y,ep,np,le,m⟩ := Form.plane free cp s₀ s₁ h root hx hy hz pr flat
    obtain ⟨δ,pd,e⟩ := scale_down (w:=2) (by grind) np
    refine ⟨δ,pd,?_⟩
    intro F q v
    apply flat_sparse m cp (Inside.center np) (Inside.center ep) law bar cg _ v
    intro u l w d i
    obtain ⟨i,j,k,t⟩ := q u l w d i
    exact ⟨interior_box i (by grind),interior_box j (by grind),interior_box k (by grind),t⟩
  obtain ⟨δ,g,m⟩ := Form.bent_sparse cp bar cg hx hy hz flat
  refine ⟨δ,g,fun F q _ => m F ?_⟩
  intro u v w d i
  obtain ⟨a,b,c,t⟩ := q u v w d i
  exact ⟨Tube.vars a b c,t⟩


theorem Form.separate (cp : Supremum K) (hz : p.der .z x y z ≠ 0) :
    ∃ δ : K, 0<δ ∧ ∀u v w w' : K, Box δ (u-x) → Box δ (v-y) →
      Box δ (w-z) → Box δ (w'-z) → p.at3 u v w=0 → p.at3 u v w'=0 → w=w' := by
  obtain ⟨δ,pd,h⟩ := Form.signAt cp .z hz
  refine ⟨δ,pd,?_⟩
  intro u v w w' a b c c' d f
  have nz := (h _ _ (Tube.vars a b c) (Tube.vars a b c')).ne
  have q := p.balance id u u v v w w'
  change p.eqn id u v w=0 at d
  change p.eqn id u v w'=0 at f
  rw [d,f] at q
  grind

theorem Form.duet {q : Form K} (cp : Supremum K) (law : NoCode V K)
    (bar : Barrier V K) (cg : Cages V K)
    (s₀ : S 0) (s₁ : S 1) (h : Defined S p) (root : p.at3 x y z=0)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (pr : Principal S p x y z) (hq : q.der .z z d x ≠ 0) :
    ∃ δ : K, 0<δ ∧ ∀F : Palette.Task K,
      (∀u v w r, Focus F u v w r → Box δ (u-x) ∧ Box δ (v-y) ∧ Box δ (w-z) ∧ Box δ (r-d) ∧
        p.at3 u v w=0 ∧ q.at3 w r u=0) → Avoid V F := by
  obtain ⟨s,ps,hp⟩ := Form.patch cp law bar cg s₀ s₁ h root hx hy hz pr
  obtain ⟨t,pt,k⟩ := Form.separate cp hq
  obtain ⟨δ,pd,ds,dt⟩ := small ps pt
  refine ⟨δ,pd,?_⟩
  intro F l
  apply hp
  · intro u v w r a
    obtain ⟨i,j,g,_,b,_⟩ := l _ _ _ _ a
    exact ⟨i.widen ds,j.widen ds,g.widen ds,b⟩
  intro u v w r u' v' a b
  obtain ⟨i,_,g,h,_,z⟩ := l _ _ _ _ a
  obtain ⟨j,_,_,_,_,z'⟩ := l _ _ _ _ b
  exact k _ _ _ _ (g.widen dt) (h.widen dt) (i.widen dt) (j.widen dt) z z'

end
end Array101.Bend
#print axioms Array101.Bend.Form.patch
#print axioms Array101.Bend.Form.duet

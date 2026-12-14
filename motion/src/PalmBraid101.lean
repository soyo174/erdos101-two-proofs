import PalmGraph101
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

variable {η : K} {Y Z : K → K → K}
def Inside (x δ a : K) := Interior (x-δ) (x+δ) a

theorem Inside.tube (h : Inside x δ a) : Box δ (a-x) := by
  unfold Inside Interior at h;unfold Box;grind

theorem Inside.extend (h : Inside x δ a) (le : δ ≤ ε) : Inside x ε a := by
  unfold Inside Interior at *;grind

theorem Inside.center (p : 0 < δ) : Inside x δ x := by
  unfold Inside Interior;grind

structure Braid (p : Form K) (x y z δ ε η : K) (Y Z : K → K → K) : Prop where
  ep : 0 < ε
  np : 0 < η
  ed : ε ≤ δ
  ne : η ≤ ε
  clear : Clear p (vars x y z) δ
  along : ∀ u v, Inside x ε u → Inside y ε v →
    Inside z δ (Z u v) ∧ p.at3 u v (Z u v) = 0
  across : ∀ u w, Inside x η u → Inside z η w →
    Inside y ε (Y u w) ∧ p.at3 u (Y u w) w = 0

theorem Form.braid (cp : Supremum K) (h : Clear p (vars x y z) δ)
    (q : p.at3 x y z = 0) (pd : 0 < δ) :
    ∃ ε η Y Z, Braid p x y z δ ε η Y Z := by
  obtain ⟨s,sp,sd,g⟩ := Form.around cp h q .z pd
  obtain ⟨t,tp,ts,k⟩ := Form.around cp (h.small sd) q .y sp
  have za (u v : K) : ∃ w, Inside x s u → Inside y s v →
      Inside z δ w ∧ p.at3 u v w=0 := by
    by_cases l : Inside x s u ∧ Inside y s v
    · obtain ⟨w,iw,pw⟩ := g _ (Tube.vars l.1.tube l.2.tube (Inside.center sp (x:=z)).tube)
      have : plug (vars u v z) .z w = vars u v w := by funext j;cases j <;> rfl
      rw [this] at pw
      exact ⟨w,fun _ _ => ⟨iw,pw⟩⟩
    exact ⟨z,fun a b => False.elim (l ⟨a,b⟩)⟩
  have ya (u w : K) : ∃ v, Inside x t u → Inside z t w →
      Inside y s v ∧ p.at3 u v w=0 := by
    by_cases l : Inside x t u ∧ Inside z t w
    · obtain ⟨v,iv,pv⟩ := k _ (Tube.vars l.1.tube (Inside.center tp (x:=y)).tube l.2.tube)
      have : plug (vars u y w) .y v = vars u v w := by funext j;cases j <;> rfl
      rw [this] at pv
      exact ⟨v,fun _ _ => ⟨iv,pv⟩⟩
    exact ⟨y,fun a b => False.elim (l ⟨a,b⟩)⟩
  exact ⟨s,t,fun u w => choose (ya u w),fun u v => choose (za u v),
    sp,tp,sd,ts,h,fun u v => choose_spec (za u v),fun u w => choose_spec (ya u w)⟩

variable (h : Braid p x y z δ ε η Y Z)
include h

theorem Braid.tube (aa : Inside x ε a) (bb : Inside y ε b) :
    Tube δ (vars x y z) (vars a b (Z a b)) :=
  Tube.vars (aa.tube.widen h.ed) (bb.tube.widen h.ed) (h.along _ _ aa bb).1.tube

theorem Braid.rr (aa : Inside x ε a) (bb : Inside y ε b) (i : Axis) :
    p.der i a b (Z a b) ≠ 0 :=
  (h.clear i _ _ (h.tube aa bb) (h.tube aa bb)).ne

theorem Braid.unify (aa : Inside x η a) (cc : Inside z η c) : Z a (Y a c)=c := by
  obtain ⟨yy,py⟩ := h.across _ _ aa cc
  have ia := aa.extend h.ne
  have uv := h.tube ia yy
  exact h.clear.unique (i:=.z) uv (Tube.vars (ia.tube.widen h.ed) (yy.tube.widen h.ed)
    ((cc.extend h.ne).tube.widen h.ed)) (by intro j w;cases j <;> first | rfl | contradiction)
    (h.along _ _ ia yy).2 py

theorem Braid.single (aa : Inside x η a) (cc : Inside z η c) (dd : Inside z η d)
    (eq : Y a c=Y a d) : c=d :=
  (h.unify aa cc).symm.trans ((congrArg (Z a) eq).trans (h.unify aa dd))

theorem Braid.unique (aa : Inside x η a) (bb : Inside y ε b) (cc : Inside z η c)
    (eq : p.at3 a b c=0) : b=Y a c := by
  have ux := (aa.extend h.ne).tube.widen h.ed
  have wz := (cc.extend h.ne).tube.widen h.ed
  obtain ⟨yy,py⟩ := h.across _ _ aa cc
  exact h.clear.unique (i:=.y) (Tube.vars ux (bb.tube.widen h.ed) wz)
    (Tube.vars ux (yy.tube.widen h.ed) wz) (by intro j w;cases j <;> first | rfl | contradiction)
    eq py

theorem Braid.dx (cp : Supremum K) (aa : Inside x ε a) (bb : Inside y ε b) :
    Grad A (fun t => Z t b) a (p.dx a b (Z a b)) := by
  have f : Arc p (fun t => vars t b (Z t b)) (x-ε) (x+ε) δ (vars x y z) .x .z :=
    ⟨by decide,fun _ => rfl,by intro t i m n;cases i <;> first | rfl | contradiction,
      h.clear,fun t e => ⟨h.tube e bb,(h.along _ _ e bb).2⟩⟩
  exact f.rate cp aa

theorem Braid.dy (cp : Supremum K) (aa : Inside x ε a) (bb : Inside y ε b) :
    Grad A (Z a) b (p.dy a b (Z a b)) := by
  have f : Arc p (fun t => vars a t (Z a t)) (y-ε) (y+ε) δ (vars x y z) .y .z :=
    ⟨by decide,fun _ => rfl,by intro t i m n;cases i <;> first | rfl | contradiction,
      h.clear,fun t e => ⟨h.tube aa e,(h.along _ _ aa e).2⟩⟩
  exact f.rate cp bb

omit h in
def Form.ratio (p : Form K) (Z : K → K → K) (a b : K) :=
  p.der .x a b (Z a b) * (p.der .y a b (Z a b))⁻¹

theorem Braid.level (cp : Supremum K) (aa : Inside x η a) (cc : Inside z η c) :
    Grad A (fun t => Y t c) a (0 - p.ratio Z a (Y a c)) := by
  have f : Arc p (fun t => vars t (Y t c) c) (x-η) (x+η) δ (vars x y z) .x .y := by
    refine ⟨by decide,fun _ => rfl,by intro t i m n;cases i <;> first | rfl | contradiction,
      h.clear,?_⟩
    intro t e
    obtain ⟨ie,pe⟩ := h.across _ _ e cc
    have a' := h.tube (Inside.extend e h.ne) ie
    rw [h.unify e cc] at a'
    exact ⟨a',pe⟩
  unfold Form.ratio
  rw [h.unify aa cc]
  rw [show ∀ r s:K, 0-r*s⁻¹ = slope r s by intros;unfold slope;grind]
  exact f.rate cp aa

end
end Array101.Bend
#print axioms Array101.Bend.Form.braid
#print axioms Array101.Bend.Braid.level

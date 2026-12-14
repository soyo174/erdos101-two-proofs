import ExtremalBase101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

variable {f g : K → K} {e l : K}

def Local (f : K → K) := ∃ b : K, ∀ z : K, Box 1 z → Box b (f z)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem localId : Local (fun t : K => t) := ⟨1,fun _ h => h⟩
theorem localConst (a : K) : Local (fun _ : K => a) := by
  obtain ⟨b,_,ha,_⟩ := cap a a
  exact ⟨b,fun _ _ => ha⟩

theorem Local.add (p : Local f) (q : Local g) : Local (fun z => f z + g z) := by
  obtain ⟨b,h⟩ := p; obtain ⟨c,k⟩ := q
  refine ⟨b+c,fun t ht => ?_⟩
  have := h t ht
  have := k t ht
  unfold Box at *; grind

theorem Local.mul (p : Local f) (q : Local g) : Local (fun z => f z * g z) := by
  obtain ⟨b,h⟩ := p; obtain ⟨c,k⟩ := q
  exact ⟨b*c,fun t ht => (h t ht).prod (k t ht)⟩

def Jet (f : K → K) (a b c : K) :=
  ∃ R : K → K, Local R ∧ ∀ t : K, f t = a+t*(b+t*(c+t*R t))

theorem jetId : Jet (fun t : K => t) 0 1 0 :=
  ⟨fun _ => 0,localConst _,by intro; grind⟩

theorem jetConst (a : K) : Jet (fun _ : K => a) a 0 0 :=
  ⟨fun _ => 0,localConst _,by intro; grind⟩

theorem jetStep (a b : K) : Jet (fun t : K => a+t*b) a b 0 :=
  ⟨fun _ => 0,localConst _,by intro; grind⟩

theorem Jet.add (p : Jet f a b c) (q : Jet g d e l) :
    Jet (fun z => f z + g z) (a+d) (b+e) (c+l) := by
  obtain ⟨R,r,er⟩ := p; obtain ⟨S,k,es⟩ := q
  exact ⟨_,r.add k,fun t => by dsimp only; rw [er t, es t]; grind⟩

theorem Jet.sub (p : Jet f a b c) (q : Jet g d e l) :
    Jet (fun z => f z - g z) (a-d) (b-e) (c-l) := by
  obtain ⟨R,r,er⟩ := p; obtain ⟨S,k,es⟩ := q
  exact ⟨_,r.add ((localConst (-1)).mul k),fun t => by dsimp only; rw [er t, es t]; grind⟩

theorem Jet.mul (p : Jet f a b c) (q : Jet g d e l) :
    Jet (fun z => f z * g z) (a*d) (b*d+a*e) (c*d+b*e+a*l) := by
  obtain ⟨R,r,er⟩ := p; obtain ⟨S,k,es⟩ := q
  have C := (localConst c).add (localId.mul r)
  have L := (localConst l).add (localId.mul k)
  have T := ((localConst a).mul k).add ((localConst d).mul r)
  exact ⟨_,(T.add ((C.mul (localConst e)).add ((localConst b).mul L))).add
      (localId.mul (C.mul L)),fun t => by dsimp only; rw [er t, es t]; grind⟩

theorem jetSum {A B C : I → K} {F : K → I → K}
    (p : ∀ i ∈ u, Jet (fun t => F t i) (A i) (B i) (C i)) :
    Jet (fun t => tot u (F t)) (tot u A) (tot u B) (tot u C) := by
  induction u with
  | nil => simp only [tn]; exact jetConst _
  | cons i u ih =>
    simp only [tc]
    exact (p i (by simp)).add (ih (fun _ hi => p _ (by simp [hi])))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Jet.convert (p : Jet f a b c)
    (fe : ∀ t, f t = g t) (ea : a = d) (eb : b = e) (ec : c = l) : Jet g d e l := by
  rw [← funext fe, ←ea, ←eb, ←ec]; exact p

theorem Jet.sq (p : Jet f a b c) :
    Jet (fun t => f t ^ 2) (a^2) (2*a*b) (2*a*c+b^2) :=
  (p.mul p).convert (by intro; grind) (by grind) (by grind) (by grind)

theorem Jet.cube (p : Jet f a b c) :
    Jet (fun t => f t ^ 3) (a^3) (3*a^2*b) (3*a^2*c+3*a*b^2) :=
  (p.sq.mul p).convert (by intro; grind) (by grind) (by grind) (by grind)


theorem Local.fade (p : Local f) (h : 0 < a) :
    ∃ δ : K, 0 < δ ∧ ∀ z : K, Box δ z → Box a (z*f z) := by
  obtain ⟨b,hb⟩ := p
  have n := hb 0 (by unfold Box; grind)
  obtain ⟨v,vp,ve⟩ := scale_down (t:=a) (w:=b+1) (by unfold Box at n; grind) h
  obtain ⟨δ,dp,dv,d1⟩ := small vp (show (0:K) < 1 by grind)
  exact ⟨δ,dp,fun z hz => by
    have r := (hz.widen dv).prod (hb z (hz.widen d1))
    exact r.widen (by grind)⟩

theorem flatOne (p : Local f) (h : ∀ z : K, 0 ≤ z*(a+z*f z)) : a = 0 := by
  by_cases u : 0 < a
  · obtain ⟨δ,dp,de⟩ := scale_down (w:=2) (t:=a) (by grind) u
    obtain ⟨t,tp,ht⟩ := p.fade dp
    have ht' := (ht (-t) (by unfold Box; grind)).1
    have := OrderedRing.mul_pos tp (show 0 < a+(-t)*f (-t) by grind)
    have := h (-t)
    grind
  by_cases v : a < 0
  · obtain ⟨δ,dp,de⟩ := scale_down (w:=2) (t:=-a) (by grind) (by grind)
    obtain ⟨t,tp,ht⟩ := p.fade dp
    have ht' := (ht t (by unfold Box; grind)).2
    have := OrderedRing.mul_pos tp (show 0 < -(a+t*f t) by grind)
    have := h t
    grind
  grind

theorem flatTwo (p : Local f) (h : ∀ z : K, 0 ≤ z^2*(a+z*f z)) : 0 ≤ a := by
  by_cases v : a < 0
  · obtain ⟨δ,dp,de⟩ := scale_down (w:=2) (t:=-a) (by grind) (by grind)
    obtain ⟨t,tp,ht⟩ := p.fade dp
    have ht' := (ht t (by unfold Box; grind)).2
    have := OrderedRing.mul_pos (ppos tp 2) (show 0 < -(a+t*f t) by grind)
    have := h t
    grind
  grind

theorem Jet.min (p : Jet f a b c) (q : Jet g a e l) (h : ∀ z : K, f z ≤ g z) :
    b = e ∧ c ≤ l := by
  obtain ⟨R,k,eq⟩ := q.sub p
  have hh (z : K) : 0 ≤ z*((e-b)+z*((l-c)+z*R z)) := by
    have := eq z
    have := h z
    grind
  have z0 : e-b = 0 := flatOne ((localConst (l-c)).add (localId.mul k)) hh
  have : 0 ≤ l-c := flatTwo k (fun z => by have h' := hh z; rw [z0] at h'; grind)
  grind

#print axioms Jet.min

end
end Array101.Law

import ApertureMean101
/- A lower primitive by secant prices. No Riemann sums, integrals or imported analytic libraries. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}

def Price (f:K→K) (x y z:K) := ∃t,Interval x y t ∧ z≤(y-x)*f t
def Minor (f:K→K) (a b:K) (g:K→K) :=
  ∀x y,a≤x→x≤y→y≤b→Price f x y (g y-g x)
def Charge (f:K→K) (a b z:K) := ∃g,Minor f a b g ∧ g b-g a=z
def RegularOn (A:Ultra) (f:K→K) (a b:K) := ∀x,Interval a b x→Regular A f x


theorem Price.merge {u v:K} (h:Price f a b u) (j:Price f b c v) : Price f a c (u+v) := by
  obtain ⟨x,i,r⟩:=h
  obtain ⟨y,w,d⟩:=j
  unfold Interval at i w
  by_cases e:f x≤f y
  · have m:=OrderedRing.mul_le_mul_of_nonneg_left e (show 0≤b-a by grind)
    exact ⟨y,by unfold Interval;grind,by grind⟩
  have m:=OrderedRing.mul_le_mul_of_nonneg_left (show f y≤f x by grind)
    (show 0≤c-b by grind)
  exact ⟨x,by unfold Interval;grind,by grind⟩

omit [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Minor.local (p:Minor f a b g) (i:a≤x) (j:y≤b) : Minor f x y g := by
  intro u v s d t
  exact p _ _ (Std.le_trans i s) d (Std.le_trans t j)

def splice (g h:K→K) (b t:K) := if t≤b then g t else g b+(h t-h b)

theorem Charge.merge {u v:K} (i:a≤b) (j:b≤c)
    (p:Charge f a b u) (q:Charge f b c v) : Charge f a c (u+v) := by
  obtain ⟨g,r,rfl⟩:=p
  obtain ⟨h,s,rfl⟩:=q
  have lo (x:K) (z:x≤b) : splice g h b x=g x:=if_pos z
  have hi (x:K) (z:b≤x) : splice g h b x=g b+(h x-h b) := by
    unfold splice
    split <;> grind
  refine ⟨splice g h b,?_,by rw [lo _ i,hi _ j];grind⟩
  intro x y l m o
  by_cases e:y≤b
  · rw [lo _ e,lo _ (Std.le_trans m e)]
    exact r x y l m e
  have w:b≤y:=by grind
  by_cases q:b≤x
  · rw [hi _ q,hi _ w,show g b+(h y-h b)-(g b+(h x-h b))=h y-h x by grind]
    exact s x y q m o
  have x0:x≤b:=by grind
  rw [lo _ x0,hi _ w,show g b+(h y-h b)-g x=g b-g x+(h y-h b) by grind]
  exact (r x b l x0 (Std.le_refl _)).merge (s b y (Std.le_refl _) w o)

theorem low_charge (j:∀x,Interval a b x→t≤f x) :
    Charge f a b ((b-a)*t) := by
  refine ⟨fun x=>x*t,?_,by grind⟩
  intro x y l v w
  have p:=OrderedRing.mul_le_mul_of_nonneg_left (j x ⟨l,Std.le_trans v w⟩)
    (show 0≤y-x by grind)
  exact ⟨x,⟨Std.le_refl _,v⟩,by grind⟩

theorem high_charge (e:a≤b) (j:∀x,Interval a b x→f x≤t) :
    ∀z,Charge f a b z→z≤(b-a)*t := by
  rintro _ ⟨g,p,rfl⟩
  obtain ⟨x,q,r⟩:=p a b (Std.le_refl _) e (Std.le_refl _)
  exact Std.le_trans r (OrderedRing.mul_le_mul_of_nonneg_left (j _ q) (by grind))

def Apex (P:K→Prop) (x:K) :=
  (∀z,P z→z≤x) ∧ (∀w,(∀z,P z→z≤w)→x≤w)
def fare (f:K→K) (a b:K) :=
  if h:∃x,Apex (Charge f a b) x then Classical.choose h else 0

theorem fares (cp:Supremum K) (g:a≤b) (h:RegularOn A f a b) :
    Apex (Charge f a b) (fare f a b) := by
  obtain ⟨i,_,l⟩:=trough cp g h
  obtain ⟨j,_,t⟩:=summit cp g h
  have u:∃x,Apex (Charge f a b) x :=
    cp _ ⟨_,low_charge l⟩ ⟨_,high_charge g t⟩
  rw [fare,dif_pos u]
  exact Classical.choose_spec u

theorem fare_bounds (cp:Supremum K) (g:a≤b) (h:RegularOn A f a b) :
    ∃i j,Interval a b i ∧ Interval a b j ∧
      (b-a)*f i ≤ fare f a b ∧ fare f a b ≤ (b-a)*f j := by
  obtain ⟨i,p,l⟩:=trough cp g h
  obtain ⟨j,r,t⟩:=summit cp g h
  have u:=fares cp g h
  exact ⟨i,j,p,r,u.1 _ (low_charge l),u.2 _ (high_charge g t)⟩

theorem fare_sum (cp:Supremum K) (i:a≤b) (j:b≤c) (h:RegularOn A f a c) :
    fare f a c = fare f a b + fare f b c := by
  have L:=fares cp i (f:=f) (A:=A) (fun u m=>h _ ⟨m.1,Std.le_trans m.2 j⟩)
  have R:=fares cp j (f:=f) (A:=A) (fun u m=>h _ ⟨Std.le_trans i m.1,m.2⟩)
  have M:=fares cp (Std.le_trans i j) h
  have a1:fare f a c≤fare f a b+fare f b c := by
    apply M.2
    rintro _ ⟨g,d,rfl⟩
    have p:=L.1 _ ⟨g,d.local (Std.le_refl _) j,rfl⟩
    have q:=R.1 _ ⟨g,d.local i (Std.le_refl _),rfl⟩
    grind
  have a2:fare f a b≤fare f a c-fare f b c := by
    apply L.2
    intro l z
    have m:fare f b c≤fare f a c-l := by
      apply R.2
      intro r w
      have:=M.1 _ (Charge.merge i j z w)
      grind
    grind
  grind
end
end Aperture101.Sundial

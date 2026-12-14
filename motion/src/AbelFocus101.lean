import AbelReceipt101
namespace Array101.Abel.Monochrome
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

open Aperture101.Net (dots Shines)
open CapChart101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open CapBall101 (convert Reorder)
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {l : List (CapAD101.Quad V)} {Z : CapAD101.Quad V → K × K}
  {Curve : (V → Prop) → Prop}


theorem usedSize (s : List V) (A B C D : V → Prop) :
    count s (fun v => A v ∨ B v ∨ C v ∨ D v) ≤
      count s A + count s B + count s C + count s D := by
  simp only [count_total,←total_plus]
  apply total_mono
  intro i _
  unfold yes
  grind

theorem physicalPairs (s : List V) (t : List E) (P Q : V → Prop) (f g : E → V)
    (nd : t.Nodup) (gr : ∀ e ∈ t, f e ∈ s ∧ g e ∈ s ∧ P (f e) ∧ Q (g e))
    (inj : ∀ e ∈ t, ∀ j ∈ t, f e = f j → g e = g j → e = j) :
    t.length ≤ count s P*count s Q := by
  change t.length ≤ (select s P).length*(select s Q).length
  rw [← box_length]
  refine charge (f:=fun e => (f e,g e)) nd ?_ ?_
  · intro i hi
    obtain ⟨a,b,c,d⟩ := gr _ hi
    exact mem_box.mpr ⟨selected.mpr ⟨a,c⟩,selected.mpr ⟨b,d⟩⟩
  intro i hi j hj eq
  exact inj _ hi _ hj (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

def tariff (d : Nat) := 16*((6*d)^2)^2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pocket (fr : FrameGraph s l (point x y)) (thin : ThinLines s (point x y))
    (A B C D : V → Prop)
    (gr : ∀ e ∈ l, A e.a ∧ B e.b ∧ C e.c ∧ D e.d)
    (big : k^2 < l.length) (pd : 0 < d)
    (bill : count s A * count s B + count s B * count s C + count s C * count s D
        < 6*d*l.length) :
    ∃ u : List V, u.Sublist s ∧ FrameGraph u l (point x y) ∧ ThinLines u (point x y) ∧
      k < u.length ∧ u.length^2 ≤ tariff d * l.length := by
  have ac := physicalPairs s l A C Quad.a Quad.c fr.nd
    (fun i hi => ⟨(fr.g.vertices _ hi).1,(fr.g.vertices _ hi).2.2.1,(gr _ hi).1,(gr _ hi).2.2.1⟩)
    (fun i hi j hj u v => fr.uq _ hi _ hj (i.a,i.c) (by simp [edges]) (by simp [edges,u,v]))
  have bd := physicalPairs s l B D Quad.b Quad.d fr.nd
    (fun i hi => ⟨(fr.g.vertices _ hi).2.1,(fr.g.vertices _ hi).2.2.2,(gr _ hi).2.1,(gr _ hi).2.2.2⟩)
    (fun i hi j hj u v => fr.uq _ hi _ hj (i.b,i.d) (by simp [edges]) (by simp [edges,u,v]))
  have bc := physicalPairs s l B C Quad.b Quad.c fr.nd
    (fun i hi => ⟨(fr.g.vertices _ hi).2.1,(fr.g.vertices _ hi).2.2.1,(gr _ hi).2.1,(gr _ hi).2.2.1⟩)
    (fun i hi j hj u v => fr.uq _ hi _ hj (i.b,i.c) (by simp [edges]) (by simp [edges,u,v]))
  let w := select s (fun v => A v ∨ B v ∨ C v ∨ D v)
  have sub : w.Sublist s := List.filter_sublist
  have good : FrameGraph w l (point x y) := by
    apply fr.restrict sub (List.Sublist.refl _)
    intro i hi
    obtain ⟨a,b,c,d⟩ := gr i hi
    obtain ⟨a',b',c',d'⟩ := fr.g.vertices _ hi
    exact ⟨selected.mpr ⟨a',.inl a⟩,selected.mpr ⟨b',.inr (.inl b)⟩,
      selected.mpr ⟨c',.inr (.inr (.inl c))⟩,selected.mpr ⟨d',.inr (.inr (.inr d))⟩⟩
  refine ⟨w,sub,good,?_,?_,?_⟩
  · intro i hi j hj ne
    exact Nat.le_trans (CapAD101.mass_subset good.nv (fun _ h => sub.subset h) _)
      (thin _ (sub.subset hi) _ (sub.subset hj) ne)
  · have le := (Hol.Physical.sides good).2.2
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_left h 2
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left (usedSize s A B C D) 2)
    (weight (by omega) (Nat.mul_pos (by decide) pd) ac bd bc bill)

/-- A single extra star test. We never use an additive color at D. -/
def exitTest (l : List (Quad V)) (a c : V → G) : Prop :=
  ∀ e ∈ l, ∀ f ∈ l, c e.c = c f.c → e.d = f.d → a e.a = a f.a

def monochrome (l : List (Quad V)) (a b c : V → G) : Prop :=
  ∀ e ∈ l, ∀ f ∈ l, a e.a = a f.a ∧ b e.b = b f.b ∧ c e.c = c f.c

theorem focus (law : NoCode V K) (pd : 0 < d) (k : Nat) : ∃ N : Nat,
    ∀ {s : List V} {l : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
    ∀ {G : Type} [IntModule G] {a b c : V → G},
    N < s.length → s.length*s.length ≤ d*l.length →
    FrameGraph s l (point x y) → ThinLines s (point x y) →
    Shines l x y Z → Gap dots l x →
    (∀ e ∈ l, a e.a + b e.b = c e.c) → exitTest l a c →
    ∃ u : List V, ∃ F : List (Quad V), u.Sublist s ∧ F.Sublist l ∧
      FrameGraph u F (point x y) ∧ ThinLines u (point x y) ∧
      k < u.length ∧ u.length^2 ≤ tariff d * F.length ∧ monochrome F a b c := by
  obtain ⟨N,test⟩ := star law (d:=2*d*k^2+1) (Nat.succ_pos _)
  refine ⟨N,?_⟩
  intro s l x y Z G g a b c long dense fr thin sh gap add leave
  let T := fun e : Quad V => (a e.a,c e.c)
  obtain ⟨r,sl,cover,inj⟩ := Lattice.greedy (fun e f => T e = T f)
    (fun _ => rfl) (fun _ _ h => h.symm) l
  have reps := fr.restrict (List.Sublist.refl _) sl (fun _ h => fr.g.vertices _ (sl.subset h))
  have cheap : (2*d*k^2+1)*r.length < s.length*s.length := by
    apply test (Z:=Z) (a:=a) (b:=b) (c:=c) long reps thin
      (fun _ h => sh _ (sl.subset h)) (fun _ h _ j => gap _ (sl.subset h) _ (sl.subset j))
      (fun _ h => add _ (sl.subset h))
    intro e he f hf ec ea
    exact inj _ he _ hf (Prod.ext (congrArg a ea) ec)
  let A := fun e : Quad V => fun x => a x = a e.a
  let B := fun e : Quad V => fun x => b x = b e.b
  let C := fun e : Quad V => fun x => c x = c e.c
  let D := fun e : Quad V => fun x => ∃ j ∈ l, j.d = x ∧ T j = T e
  have ab : rectangle r A B s := by
    intro i hi j hj x _ y _ p q u v
    apply inj _ hi _ hj
    refine Prod.ext (p.symm.trans u) ?_
    change c i.c = c j.c
    rw [← add i (sl.subset hi),← add j (sl.subset hj),p.symm.trans u,q.symm.trans v]
  have bc : rectangle r B C s := by
    intro i hi j hj x _ y _ p q u v
    apply inj _ hi _ hj
    refine Prod.ext ?_ (q.symm.trans v)
    change a i.a = a j.a
    have t := add i (sl.subset hi)
    rw [p.symm.trans u,q.symm.trans v,← add j (sl.subset hj)] at t
    grind
  have cd : rectangle r C D s := by
    intro i hi j hj x _ y _ p q u v
    obtain ⟨g,hg,gy,gt⟩ := q
    obtain ⟨k,hk,ky,kt⟩ := v
    apply inj _ hi _ hj
    rw [← gt,← kt]
    have eq : c g.c = c k.c :=
      (congrArg Prod.snd gt).trans ((p.symm.trans u).trans (congrArg Prod.snd kt).symm)
    exact Prod.ext (leave _ hg _ hk eq (gy.trans ky.symm)) eq
  obtain ⟨i,hi,long',bill⟩ := choose (T:=T) (k:=k^2) reps.nd ab bc cd cover
    (by rw [Nat.pow_two];exact dense) (by rw [Nat.pow_two s.length];rw [Nat.add_mul] at cheap;omega)
  let F := pile l T i
  have sub : F.Sublist l := List.filter_sublist
  have R := fr.restrict (List.Sublist.refl _) sub (fun _ h => fr.g.vertices _ (sub.subset h))
  have own : ∀ e ∈ F, A i e.a ∧ B i e.b ∧ C i e.c ∧ D i e.d := by
    intro e m
    obtain ⟨g,j⟩ := selected.mp m
    have u : a e.a = a i.a := congrArg Prod.fst j
    have v : c e.c = c i.c := congrArg Prod.snd j
    refine ⟨u,?_,v,e,g,rfl,j⟩
    have h := add _ g
    rw [u,v,← add _ (sl.subset hi)] at h
    change b e.b = b i.b
    grind
  obtain ⟨w,sw,rw,tw,lo,pay⟩ :=
    pocket R thin (A i) (B i) (C i) (D i) own long' pd bill
  refine ⟨w,F,sw,sub,rw,tw,lo,pay,?_⟩
  intro e he f hf
  obtain ⟨p,q,r,_⟩ := own _ he
  obtain ⟨z',w',u',_⟩ := own _ hf
  exact ⟨p.trans z'.symm,q.trans w'.symm,r.trans u'.symm⟩

end
end Array101.Abel.Monochrome
#print axioms Array101.Abel.Monochrome.pocket
#print axioms Array101.Abel.Monochrome.focus
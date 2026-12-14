import AbelBlock101
import ApertureWindow101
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


attribute [local instance] Ring.intCast Semiring.natCast
open Aperture101.Burst

theorem collisions (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (hd : 0 < D) (ha : 0 < A) : ∃ J : Nat, 0 < J ∧ walls V K D A J :=
  block law bar cp D A ha (Aperture101.Burst.window V cp D A hd ha)

def toll (s : List V) (a b c : V → G) (e : Quad V) :=
  count s (fun v => a v = a e.a) + count s (fun v => b v = b e.b)
    + count s (fun v => c v = c e.c)

omit [IntModule G] in
theorem rare (s : List V) (l : List (Quad V)) (X : Quad V → V)
    (p : ∀ e ∈ l, count s (fun v => a v = a (X e)) ≤ k) :
    Sparse s l X a k := by
  intro i hi
  obtain ⟨_,e,he,rfl⟩ := Aperture101.Net.mem.mp hi
  have sub : (used s l X).Sublist s := List.filter_sublist
  exact Nat.le_trans (sub.filter (fun j => decide (a j = a (X e)))).length_le (p _ he)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expensive {A J : Nat} (pay : walls V K (2*d) A J) (jp : 0 < J)
    (size : J ≤ s.length) (dense : s.length*s.length ≤ d*l.length)
    (fr : FrameGraph s l (point x y)) (thin : ThinLines s (point x y))
    (sh : Shines l x y Z) (gap : Gap dots l x) (bx : ∀ i ∈ s, Box (A:K) (x i))
    (add : ∀ e ∈ l, a e.a+b e.b=c e.c) (leave : exitTest l a c) :
    ∃ F : List (Quad V), F.Sublist l ∧ s.length^2 ≤ 2*d*F.length ∧
      ∀ e ∈ F, s.length < 3*J*toll s a b c e := by
  let light := fun e => 3*J*toll s a b c e ≤ s.length
  let L := select l light
  let F := select l (fun e => ¬ light e)
  have split : L.length + F.length = l.length := cntSplit l light
  have sub : L.Sublist l := List.filter_sublist
  have drop : F.Sublist l := List.filter_sublist
  refine ⟨F,drop,?_,fun _ h => Nat.lt_of_not_ge (selected.mp h).2⟩
  rw [Nat.pow_two]
  apply Nat.le_of_not_gt
  intro small
  have many : s.length*s.length ≤ 2*d*L.length := by
    rw [←split,Nat.mul_add] at dense
    rw [Nat.mul_assoc] at small ⊢
    omega
  have q := pay (Z:=Z) (a:=a) (b:=b) (c:=c) size many
    (fr.restrict (List.Sublist.refl _) sub (fun _ h => fr.g.vertices _ (sub.subset h)))
    thin (fun _ h => sh _ (sub.subset h)) (fun _ h _ g => gap _ (sub.subset h) _ (sub.subset g))
    bx (fun _ h => add _ (sub.subset h))
    (fun _ h _ g => leave _ (sub.subset h) _ (sub.subset g))
  let k := s.length / (3*J)
  have clean : ∀ e ∈ L, toll s a b c e ≤ k := by
    intro e he
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 3*J)).mpr
    rw [Nat.mul_comm]
    exact (selected.mp he).2
  have p := debts_le (rare s L Quad.a (a:=a) (k:=k)
      (fun e h => by have := clean _ h; unfold toll at this; omega))
    (rare s L Quad.b (a:=b) (k:=k)
      (fun e h => by have := clean _ h; unfold toll at this; omega))
    (rare s L Quad.c (a:=c) (k:=k)
      (fun e h => by have := clean _ h; unfold toll at this; omega))
  have cost : 3*J*k ≤ s.length := Nat.mul_div_le _ _
  have eq : J*(3*(s.length*k)) = s.length*(3*J*k) := by ac_rfl
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left J p)
    (eq.symm ▸ Nat.mul_le_mul_left s.length cost)) q

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem group (pd : 0 < d) (size : 0 < s.length) (dense : s.length^2 ≤ d*l.length)
    (fr : FrameGraph s l (point x y))
    (add : ∀ e ∈ l, a e.a+b e.b=c e.c) (leave : exitTest l a c)
    (costly : ∀ e ∈ l, s.length < k*toll s a b c e) :
    ∃ F : List (Quad V), F.Sublist l ∧
      s.length^2 ≤ (k^2*tariff d)*F.length ∧ monochrome F a b c := by
  let T := fun e : Quad V => (a e.a,c e.c)
  obtain ⟨r,sl,cover,inj⟩ := Lattice.greedy (fun e f => T e = T f)
    (fun _ => rfl) (fun _ _ h => h.symm) l
  have reps := fr.restrict (List.Sublist.refl _) sl (fun _ h => fr.g.vertices _ (sl.subset h))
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
  obtain ⟨i,hi,long',bill⟩ := choose (T:=T) (k:=0) reps.nd ab bc cd cover
    dense (by simpa only [Nat.mul_zero,Nat.zero_mul] using Nat.pow_pos (n:=2) size)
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
  have ac := physicalPairs s F (A i) (C i) Quad.a Quad.c R.nd
    (fun i hi => ⟨(R.g.vertices _ hi).1,(R.g.vertices _ hi).2.2.1,(own _ hi).1,(own _ hi).2.2.1⟩)
    (fun i hi j hj u v => R.uq _ hi _ hj (i.a,i.c) (by simp [edges]) (by simp [edges,u,v]))
  have bd := physicalPairs s F (B i) (D i) Quad.b Quad.d R.nd
    (fun i hi => ⟨(R.g.vertices _ hi).2.1,(R.g.vertices _ hi).2.2.2,(own _ hi).2.1,(own _ hi).2.2.2⟩)
    (fun i hi j hj u v => R.uq _ hi _ hj (i.b,i.d) (by simp [edges]) (by simp [edges,u,v]))
  have bc := physicalPairs s F (B i) (C i) Quad.b Quad.c R.nd
    (fun i hi => ⟨(R.g.vertices _ hi).2.1,(R.g.vertices _ hi).2.2.1,(own _ hi).2.1,(own _ hi).2.2.1⟩)
    (fun i hi j hj u v => R.uq _ hi _ hj (i.b,i.c) (by simp [edges]) (by simp [edges,u,v]))

  have bill' := weight long' (Nat.mul_pos (by decide : 0 < 6) pd) ac bd bc bill
  have large := costly _ (sl.subset hi)
  have q : toll s a b c i ≤ count s (A i)*1 + count s (B i) + count s (C i) + count s (D i) := by
    rw [Nat.mul_one]
    exact Nat.le_add_right _ _
  have both := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt large) (Nat.mul_le_mul_left k q)) 2
  rw [Nat.mul_one,Nat.mul_pow] at both
  refine ⟨F,sub,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_trans both (Nat.mul_le_mul_left _ bill')
  intro e he f hf
  obtain ⟨p,q,r,_⟩ := own _ he
  obtain ⟨z',w',u',_⟩ := own _ hf
  exact ⟨p.trans z'.symm,q.trans w'.symm,r.trans u'.symm⟩

def Retain (V K : Type) [Field K] [LE K] (D A M J : Nat) : Prop :=
  ∀ {G : Type} [IntModule G] {s : List V} {t : List (Quad V)} {x y : V → K}
    {Z : Quad V → K × K} {a b c : V → G},
    M ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
    ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
    (∀ i∈s,Box (A:K) (x i)) →
    (∀ e∈t,a e.a+b e.b=c e.c) → exitTest t a c →
    ∃ F : List (Quad V), F.Sublist t ∧ s.length^2 ≤ J*F.length ∧ monochrome F a b c

theorem collapse (law : NoCode V K) (bar : Hol.Physical.Barrier V K) (cp : Supremum K)
    (D A : Nat) (hd : 0 < D) (ha : 0 < A) : ∃ M J : Nat, 0 < M ∧ 0 < J ∧ Retain V K D A M J := by
  have pd := Nat.mul_pos (by decide : 0 < 2) hd
  obtain ⟨J,hJ,co⟩ := collisions law bar cp _ A pd ha
  have pt : 0 < tariff (2*D) :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) pd)))
  have pos := Nat.mul_pos (by decide : 0 < 3) hJ
  refine ⟨J,(3*J)^2*tariff (2*D),hJ,Nat.mul_pos (Nat.pow_pos pos) pt,?_⟩
  intro G g s t x y Z a b c size dense fr thin sh gap bx add leave
  obtain ⟨L,sub,many,bill⟩ := expensive co hJ size dense fr thin sh gap bx add leave
  have R := fr.restrict (List.Sublist.refl _) sub (fun _ h => fr.g.vertices _ (sub.subset h))
  obtain ⟨F,take,big,mono⟩ := group (a:=a) (b:=b) (c:=c) pd (Nat.lt_of_lt_of_le hJ size)
    many R (fun _ h => add _ (sub.subset h)) (fun _ h _ j => leave _ (sub.subset h) _ (sub.subset j))
    bill
  exact ⟨F,take.trans sub,big,mono⟩

end
end Array101.Abel.Monochrome
#print axioms Array101.Abel.Monochrome.collisions
#print axioms Array101.Abel.Monochrome.collapse
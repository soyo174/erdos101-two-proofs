import BandToll101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}

structure Sides (s : List V) (t : List E) (a b c : E → V) (u v : V → K) : Prop where
  nd : t.Nodup
  atA : known s t a
  atB : known s t b
  atC : known s t c
  ab : Clear t a b
  ac : Clear t a c
  bc : Clear t b c
  compatible : ∀e∈t,∀f∈t,c e=c f → (u (a e)=u (a f) ↔ v (b e)=v (b f))

theorem Sides.flip (z : Sides s t a b c u v) : Sides s t b a c v u :=
  ⟨z.nd,z.atB,z.atA,z.atC,fun _ h _ q i j => z.ab _ h _ q j i,
   z.bc,z.ac,fun _ h _ q i => (z.compatible _ h _ q i).symm⟩

theorem Sides.thin (z : Sides s t a b c u v) (r : l.Sublist t) :
    Sides s l a b c u v :=
  ⟨z.nd.sublist r,fun _ h => z.atA _ (r.subset h),fun _ h => z.atB _ (r.subset h),
   fun _ h => z.atC _ (r.subset h),fun _ h _ q => z.ab _ (r.subset h) _ (r.subset q),
   fun _ h _ q => z.ac _ (r.subset h) _ (r.subset q),
   fun _ h _ q => z.bc _ (r.subset h) _ (r.subset q),
   fun _ h _ q => z.compatible _ (r.subset h) _ (r.subset q)⟩

def Comparable (s : List V) (a b : E → V) (u v : V → K) (k : Nat) (e : E) :=
  fiber s u (a e) ≤ k*fiber s v (b e)

theorem Sides.income (z : Sides s t a b c u v)
    (too : ∀e∈t,¬Comparable s a b u v k e) (i : V) :
    k*(block t c i).length ≤ s.length := by
  let B := block t c i
  let f := fun e => u (a e)
  rw [←bills B f, ←total_const]
  refine Nat.le_trans (total_mono _ ?_) (prepaid (OrderCut.nodup B f) s u)
  intro x hx
  obtain ⟨e,he,rfl⟩ := bank_in.mp hx
  obtain ⟨et,ec⟩ := select_in he
  have lo : k*fiber s v (b e) < fiber s u (a e) := Nat.lt_of_not_ge (too e et)
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_of_lt lo)
  refine Abel.charge (f:=b) (z.nd.sublist (OrderCut.sub.trans OrderCut.sub)) ?_ ?_
  · intro g hg
    obtain ⟨h,eq⟩ := select_in hg
    obtain ⟨gt,gc⟩ := select_in h
    exact picked.mpr ⟨z.atB g gt,(z.compatible g gt e et (gc.trans ec.symm)).mp eq⟩
  intro g hg h hh eq
  obtain ⟨g1,g2⟩ := select_in (select_in hg).1
  obtain ⟨h1,h2⟩ := select_in (select_in hh).1
  exact z.bc _ g1 _ h1 eq (g2.trans h2.symm)

theorem Sides.less (z : Sides s t a b c u v) (k : Nat) :
    k*count t (fun e => ¬Comparable s a b u v k e) ≤ s.length*s.length := by
  let l := Hol.select t (fun e => ¬Comparable s a b u v k e)
  have w : Sides s l a b c u v := z.thin List.filter_sublist
  refine Nat.le_trans (Nat.mul_le_mul_left k (OrderCut.complete _ w.atC)) ?_
  rw [←total_const]
  exact total_le _ _ _ (fun i _ => w.income (fun _ h => (select_in h).2) i)

theorem Sides.steady (z : Sides s t a b c u v)
    (size : s.length*s.length≤d*t.length) :
    ∃l : List E,l.Sublist t ∧ s.length*s.length≤2*d*l.length ∧
    ∀e∈l,Comparable s a b u v (4*d) e ∧ Comparable s b a v u (4*d) e := by
  let g := Comparable s a b u v (4*d)
  let h := Comparable s b a v u (4*d)
  let l := Hol.select t g
  have s1 : l.Sublist t := List.filter_sublist
  refine ⟨Hol.select l h,List.filter_sublist.trans s1,?_,fun _ p =>
    ⟨(select_in (select_in p).1).2,(select_in p).2⟩⟩
  have j : 4*d*count t (fun e => ¬g e) ≤ s.length*s.length := z.less _
  have i : 4*d*count l (fun e => ¬h e) ≤ s.length*s.length := (z.thin s1).flip.less _
  have r : d*l.length + d*count t (fun e => ¬g e)=d*t.length := by
    rw [←Nat.mul_add];exact congrArg (d*·) (cntSplit t g)
  have r' := congrArg (d*·) (cntSplit l h)
  rw [Nat.mul_add] at r'
  rw [Nat.mul_assoc] at j i ⊢
  change s.length*s.length≤2*(d*count l h)
  omega
end
end Array101.Band
#print axioms Array101.Band.Sides.steady
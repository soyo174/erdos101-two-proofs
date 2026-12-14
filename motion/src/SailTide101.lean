import SailTall101
import ApertureStoryboard101
import ApertureSidereal101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}

abbrev pick (k:Nat) (i:Role) (e:Quad V) := name (spinRole k i) e

theorem role_here (e:Quad V) (i:Role) : Hit dots e (name i e) := by
  cases i <;> simp [name,dots,Hit]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem designate (g:FrameGraph s t (point x y)) (r:Role) : known s t (name r) := by
  intro e he
  obtain ⟨m,n,l,p⟩ := g.g.vertices e he
  cases r <;> first | exact m | exact n | exact l | exact p

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem seats (g:FrameGraph s t (point x y)) (k:Nat) :
    Ready s t (pick k .A) (pick k .B) (pick k .C) :=
  ⟨g.nd,designate g _,designate g _,designate g _,
    fun _ he _ hf => role_unique g (spin_ne k (by simp : Role.A≠.B)) he hf,
    fun _ he _ hf => role_unique g (spin_ne k (by simp : Role.A≠.C)) he hf,
    fun _ he _ hf => role_unique g (spin_ne k (by simp : Role.B≠.C)) he hf⟩

theorem chart (p:Spray A R H J I t x y w X Y W) (k:Nat) :
    Plot t (pick k .A) (pick k .B) (pick k .C) (pick k .D) x y w := by
  have h (i:Role) : trace t (pick k i) x y w := by
    intro e he
    have m := p.rows _ he _ (role_here e (spinRole k i))
    unfold On at m
    unfold Rail.passes Rail.ht sky pick
    grind
  exact ⟨h _,h _,h _,h _,
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.A≠.B)),
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.A≠.C)),
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.B≠.C)),
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.C≠.D))⟩

structure Tide (A:Ultra) (R:K) (d:Nat) (t:List (Quad V)) (x:V→K)
    (X Y:Nat→V→K) (W:Nat→Quad V→K×K) : Prop where
  axis : ∀e∈t,∀i:Role,Follows A (fun n=>X n (name i e)) (x (name i e))
  real : A.p (fun n=>∃s:List V,Raw s t (X n) (Y n) (W n) R ∧ s.length^2≤d*t.length)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Tide.cut (g:Tide A R d t x X Y W) (q:l.Sublist t) (sz:t.length≤B*l.length) :
    Tide A R (d*B) l x X Y W := by
  refine ⟨fun _ h=>g.axis _ (q.subset h), A.more g.real ?_⟩
  rintro n ⟨s,r,y⟩
  exact ⟨s,r.restrict q,by rw [Nat.mul_assoc];exact Nat.le_trans y (Nat.mul_le_mul_left _ sz)⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tide (p:Spray A R H J I t x y w X Y W) : Tide A R J t x X Y W :=
  ⟨fun _ h i=>p.sample.slope _ h _ (role_here _ i),
    A.more p.native_chart (fun _ ⟨s,r,q,_⟩=>⟨s,r,q⟩)⟩

theorem every {L:Type} (t:List L) (P:Nat→L→Prop)
    (ok:∀e∈t,A.p (fun n=>P n e)) : A.p (fun n=>∀e∈t,P n e) := by
  induction t with
  | nil => exact A.all (by simp)
  | cons u t ih =>
    refine A.more (A.both (ok u (by simp)) (ih (fun e i=>ok _ (List.mem_cons_of_mem _ i)))) ?_
    intro n h e i
    rcases List.mem_cons.mp i with rfl|k
    · exact h.1
    exact h.2 _ k

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Tide.show_at (g:Tide A R d t x X Y W) (big:n^2≤t.length)
    {P:Nat→Prop} (p:A.p P) :
    ∃m:Nat, P m ∧ ∃s:List V,Raw s t (X m) (Y m) (W m) R ∧ s.length^2≤d*t.length ∧
      n≤s.length := by
  obtain ⟨m,z,s,r,k⟩:=Ultra.exists_at (A.both p g.real)
  have cap := Nat.le_trans big (sides r.gr).2.2
  exact ⟨m,z,s,r,k,by
    apply Nat.le_of_not_gt
    intro no
    exact Nat.not_lt_of_ge cap (Nat.pow_lt_pow_left no (by decide))⟩

end
end Array101.Sail
#print axioms Array101.Sail.chart
#print axioms Array101.Sail.Tide.show_at
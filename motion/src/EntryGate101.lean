import WaveWall101
import OrderedCage101

/-! The normalized entrance to the short problem. This file is over Std and
contains no assumption of an existing proof of the original asymptotic. -/
namespace Entry101
open Lean.Grind Classical Aperture101
open Aperture101.Net (Stacks Inputs infinitely_many dots)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong strong)
open Array101.Abel (NoCode)
open Array101.Hol.Physical (Cages Barrier Outer)
open CapAD101 (Quad)
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000

variable {V K E : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t : List (Quad V)} {x y : V → K} {z : Quad V → K × K}
  {d m n J : Nat} {R : K}

def Source (V K : Type) [Field K] [LE K] (R : K) (d : Nat) : Prop :=
  ∀ n : Nat, ∃ (s : List V) (t : List (Quad V)) (x y : V → K) (z : Quad V → K × K),
    n ≤ s.length ∧ Raw s t x y z R ∧ Strong s t d ∧ s.length^2 ≤ 2*d*t.length

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem source (h : Stacks V K) :
    ∃ d A : Nat, 0 < d ∧ 0 < A ∧ Source V K (A:K) d := by
  obtain ⟨d,A,dp,ap,w⟩ := h
  refine ⟨d,A,dp,ap,?_⟩
  intro n
  obtain ⟨s,t,x,y,z,ns,den,g,l,a,b,c⟩ := w (2*d*n+1)
  have r : Raw s t x y z (A:K) := ⟨g,l,a,b,c⟩
  obtain ⟨u,_,q,_,f,len,bound,j⟩ := strong r (by omega) den
  have hp : 0 < 2*d := by omega
  exact ⟨u,q,x,y,z,Nat.le_of_mul_le_mul_left (by omega : 2*d*n ≤ 2*d*u.length) hp,
    f,j,bound⟩

theorem entrance (h : Inputs V E K) :
    ∃ d A : Nat, 0 < d ∧ 0 < A ∧ Source V K (A:K) d :=
  source (infinitely_many h)

def Crash (t : List (Quad V)) : Prop :=
  ∀ {G : Type} [IntModule G] (a b c : V → G),
    (∀ e ∈ t, a e.a + b e.b = c e.c) →
    ∃ e ∈ t, ∃ f ∈ t, c e.c = c f.c ∧ e.c ≠ f.c

theorem uniform (law : NoCode V K) (bar : Barrier V K) (j : Nat) (jp : 0 < j) :
    ∃ M : Nat, ∀ {s : List V} {t : List (Quad V)} {x y : V → K}
      {z : Quad V → K × K} {R : K},
      M ≤ s.length → Raw s t x y z R → s.length^2 ≤ j*t.length →
      Crash t ∧ ¬Hereditary dots s t K := by
  obtain ⟨A,u⟩ := law j jp
  obtain ⟨B,v⟩ := bar j jp
  refine ⟨A+B+1,?_⟩
  intro s t x y z R large g dense
  refine ⟨?_, v s.length (by omega) s t x y g.gr g.th (by omega) ?_⟩
  · intro G _ a b c eq
    apply Classical.byContradiction
    intro fail
    apply Nat.not_lt_of_ge dense
    rw [Nat.pow_two]
    apply u (a:=a) (b:=b) (c:=c) (by omega) g.gr g.th g.sh g.gp eq
    intro e he f hf same
    exact Classical.byContradiction (fun ne => fail ⟨e,he,f,hf,same,ne⟩)
  · exact Nat.le_trans dense (Nat.mul_le_mul_right _ (by omega : j ≤ 24*j))

/-- Counterexamples with arbitrarily large strong cores. The constants are fixed
before the threshold, the coefficient group and the purported coding. -/
theorem persistent (law : NoCode V K) (bar : Barrier V K) (h : Inputs V E K) :
    ∃ d A : Nat, 0 < d ∧ 0 < A ∧ ∀ n : Nat, ∃ (s : List V)
      (t : List (Quad V)) (x y : V → K) (z : Quad V → K × K),
      n ≤ s.length ∧ Raw s t x y z (A:K) ∧ Strong s t d ∧
      s.length^2 ≤ 2*d*t.length ∧ Crash t ∧ ¬Hereditary dots s t K := by
  obtain ⟨d,A,dp,ap,q⟩ := entrance h
  obtain ⟨M,run⟩ := uniform law bar (2*d) (by omega)
  refine ⟨d,A,dp,ap,?_⟩
  intro n
  obtain ⟨s,t,x,y,z,ns,r,j,p⟩ := q (n+M)
  exact ⟨s,t,x,y,z,by omega,r,j,p,run (by omega) r p⟩

/-- Every scale in a *single* input. The separation holds outside the cage u,
not outside its further pruned core w. The two structures use the *same* chart. -/
theorem scales (law : NoCode V K) (bar : Barrier V K) (d : Nat) (dp : 0 < d) :
    ∃ N : Nat, ∀ {s : List V} {t : List (Quad V)} {x y : V → K}
      {z : Quad V → K × K} {R : K},
      Raw s t x y z R → s.length^2 ≤ d*t.length →
      ∀ m : Nat, N ≤ m → m ≤ s.length →
      ∃ (u w : List V) (l : List (Quad V)),
        w.Sublist u ∧ u.Sublist s ∧ l.Sublist t ∧ u.length ≤ 16*m ∧
        m ≤ 6*d*(2*(1536*d)*w.length) ∧
        Raw w l x y z R ∧ Outer s u l x y z ∧
        Strong w l (1536*d) ∧ w.length^2 ≤ 2*(1536*d)*l.length ∧
        Crash l ∧ ¬Hereditary dots w l K := by
  obtain ⟨M,run⟩ := uniform law bar (2*(1536*d)) (by omega)
  refine ⟨16+6*d*(2*(1536*d)*M),?_⟩
  intro s t x y z R g den m hm hl
  obtain ⟨u,v,a,b,r,c,h,f,q,o⟩ := rich g.gr g.th g.sh den (by omega) hl
  have rc := g.restrict b
  have s' : Raw u v x y z R := ⟨r,c,rc.sh,rc.gp,fun i hi => g.bx i (a.subset hi)⟩
  have mm : m ≤ 6*d*u.length := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    apply Nat.le_trans f
    exact Nat.mul_le_mul (by rw [Nat.pow_two]; exact Nat.le_mul_self _) (Array101.Hol.Physical.sides r).2.2
  have pp : 0 < u.length := by
    apply Nat.pos_of_ne_zero
    intro ne
    rw [ne,Nat.mul_zero] at mm
    omega
  obtain ⟨w,su,l,sv,rw',sz,nq,str⟩ := strong s' pp q
  have bound := Nat.le_trans mm (Nat.mul_le_mul_left _ sz)
  have large : M ≤ w.length :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left
      (by omega : 6*d*(2*(1536*d)*M) ≤ 6*d*(2*(1536*d)*w.length)) (by omega)) (by omega)
  exact ⟨u,w,l,su,a,sv.trans b,h,bound,rw',
    fun i hi hu e he j hj => o i hi hu e (sv.subset he) j (sv.subset hj),str,nq,run large rw' nq⟩

end Entry101
#print axioms Entry101.entrance
#print axioms Entry101.persistent
#print axioms Entry101.scales

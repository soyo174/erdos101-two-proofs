import ApertureMonic101
/- Stable root selection by minimizing the square of the residual, including repeated real roots. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {U V':Nat→K}


def tiny (K:Type) [Field K] (n:Nat) : K := ((n+1:Nat):K)⁻¹

theorem tiny_pos (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (n:Nat) :
    0<tiny K n :=
  invpositive (by rw [Semiring.natCast_succ];grind)

theorem tiny_follows (cp:Supremum K) : Follows A (tiny K) 0 := by
  intro d p
  have b : ∃n:Nat,d⁻¹<(n:K) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v,w,t⟩ := cp (fun x:K=>∃n:Nat,x=(n:K)) ⟨_,0,rfl⟩ ⟨d⁻¹,by
      rintro _ ⟨n,rfl⟩
      have : ¬d⁻¹<(n:K) := fun d=>no ⟨_,d⟩
      grind⟩
    have := t (v-1) (by
      rintro _ ⟨n,rfl⟩
      have g := w _ ⟨n+1,rfl⟩
      rw [Semiring.natCast_succ] at g
      grind)
    grind
  obtain ⟨n,w⟩ := b
  apply A.tails
  refine ⟨n,fun j h=>?_⟩
  have g : d⁻¹<((j+1:Nat):K) := by
    induction h with
    | refl => rw [Semiring.natCast_succ];grind
    | step _ ih=>rw [Semiring.natCast_succ];grind
  have t:=invsmall p g
  have v:=tiny_pos K j
  unfold Box tiny at *
  grind

theorem compare_limit (a:Follows A X x) (b:Follows A Y y)
    (h:A.p (fun n=>X n≤Y n)) : x≤y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,u,v⟩ := scale_down (t:=x-y) (w:=3) (by grind) (by grind)
  obtain ⟨n,p,q,l⟩ := Ultra.exists_at (A.both h (A.both (a _ u) (b _ u)))
  unfold Box at *;grind

theorem compare_steps (a:Follows A X x) (b:Follows A Y y)
    (h:x<y) : A.p (fun n=>X n<Y n) := by
  obtain ⟨w,u,v⟩ := scale_down (t:=y-x) (w:=3) (by grind) (by grind)
  apply A.more (A.both (a _ u) (b _ u))
  intro n q;unfold Box at *;grind

def residual (l:List K) (x:K) := monic l x * monic l x

def approx (n:Nat) (l:List K) (u v z:K) :=
  u≤v→u≤z ∧ z≤v ∧ ∀y:K,u≤y→y≤v→residual l z-tiny K n≤residual l y

theorem available (cp:Supremum K) (n:Nat) (l:List K) (u v:K) :
    ∃z, approx n l u v z := by
  by_cases h:u≤v
  · let P:=fun y:K=>∃x,u≤x ∧ x≤v ∧ y=0-residual l x
    obtain ⟨a,w,t⟩ := cp P ⟨_,u,Std.le_refl _,h,rfl⟩ ⟨0,by
      rintro _ ⟨x,_,_,rfl⟩
      have g : 0 ≤ (monic l x)^2 := OrderedRing.sq_nonneg
      unfold residual
      grind⟩
    have q : ∃z,u≤z ∧ z≤v ∧ a-tiny K n<0-residual l z := by
      apply Classical.byContradiction
      intro no
      have := t (a-tiny K n) (by
        rintro _ ⟨x,i,j,rfl⟩
        have : ¬a-tiny K n<0-residual l x := fun s=>no ⟨_,i,j,s⟩
        grind)
      have := tiny_pos K n
      grind
    obtain ⟨z,i,j,b⟩ := q
    exact ⟨z,fun _=>⟨i,j,fun y c d=>by have := w _ ⟨y,c,d,rfl⟩;grind⟩⟩
  exact ⟨u,fun c=>False.elim (h c)⟩

def seek (cp:Supremum K) (n:Nat) (l:List K) (u v:K) :=
  Classical.choose (available cp n l u v)

theorem seeks (cp:Supremum K) (n:Nat) (l:List K) (u v:K) :
    approx n l u v (seek cp n l u v) :=
  Classical.choose_spec (available cp n l u v)


def Coefficients (A:Ultra) (L:Nat→List K) (l:List K) :=
  ∀⦃Y y⦄, Follows A Y y→Follows A (fun n=>monic (L n) (Y n)) (monic l y)

variable {L:Nat→List K}

theorem Coefficients.empty (A:Ultra) :
    Coefficients A (K:=K) (fun _=>[]) [] := fun _ _ _=>Follows.fixed A 1

theorem Coefficients.cons (w:Coefficients A L l) (x:Follows A X c) :
    Coefficients A (fun n=>X n::L n) (c::l) :=
  fun _ _ h=>(h.prod (w h)).sub x

theorem Coefficients.cost (w:Coefficients A L l) (x:Follows A X c) :
    Follows A (fun n=>residual (L n) (X n)) (residual l c) :=
  (w x).prod (w x)

theorem search_limit (cp:Supremum K) (w:Coefficients A L l)
    (a:Follows A U c) (b:Follows A V' d) (m:c<x) (t:x<d)
    (r:monic l x=0) (single:∀y:K,c≤y→y≤d→monic l y=0→y=x) :
    Follows A (fun n=>seek cp n (L n) (U n) (V' n)) x := by
  let X := fun n=>seek cp n (L n) (U n) (V' n)
  have run : A.p (fun n=>U n≤X n ∧ X n≤V' n ∧
      residual (L n) (X n)-tiny K n≤residual (L n) x) := by
    apply A.more (A.both (compare_steps a (Follows.fixed A _) m)
      (compare_steps (Follows.fixed A _) b t))
    intro n q
    obtain ⟨i,j,k⟩ := seeks cp n (L n) (U n) (V' n) (by grind)
    exact ⟨i,j,k _ (Std.le_of_lt q.1) (Std.le_of_lt q.2)⟩
  obtain ⟨z,zp,u,v⟩ := cap c d
  have bound : A.p (fun n=> Box (z+1) (X n)) := by
    apply A.more (A.both run (A.both (a _ OrderedRing.zero_lt_one)
      (b _ OrderedRing.zero_lt_one)))
    intro n f
    unfold Box at *;grind
  obtain ⟨y,h⟩ := Germ.bounded cp bound
  have left := compare_limit a h (A.more run fun _ u=>u.1)
  have right := compare_limit h b (A.more run fun _ u=>u.2.1)
  have e := compare_limit ((w.cost h).sub (tiny_follows cp))
    (w.cost (Follows.fixed A x)) (A.more run fun _ u=>u.2.2)
  have q : monic l y=0 := by
    unfold residual at e
    rw [r] at e
    by_cases h:0<monic l y
    · have := OrderedRing.mul_pos h h
      grind
    by_cases g:monic l y<0
    · have := OrderedRing.mul_pos (show 0<0-monic l y by grind) (show 0<0-monic l y by grind)
      grind
    grind
  rw [←single _ left right q]
  exact h

end
end Aperture101.Meridian

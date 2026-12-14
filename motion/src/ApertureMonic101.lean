import ApertureProbe101
/- Algebraic dependencies are monic equations, admitting only finitely many distinct roots. -/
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

def monic : List K→K→K
  | [],_=>1
  | a::l,x=>x*monic l x-a

def quotient (x:K) : List K→List K
  | []=>[]
  | d::l=>(0-monic (d::l) x)::quotient x l

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quotient_length (x:K) (l:List K) :
    (quotient x l).length=l.length := by
  induction l with
  | nil=>rfl
  | cons c l ih=>rw [quotient,List.length_cons,ih,List.length_cons]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem divide (x y d:K) (l:List K) :
    monic (d::l) y-monic (d::l) x=(y-x)*monic (quotient x l) y := by
  induction l generalizing d with
  | nil=>simp only [quotient,monic];grind
  | cons c l ih=>
    have := ih c
    simp only [quotient,monic] at this ⊢
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem root_list (l:List K) :
    ∃r:List K,r.length≤l.length ∧ ∀x,monic l x=0→x∈r := by
  suffices ∀n:Nat,∀l:List K,l.length≤n→
      ∃r:List K,r.length≤l.length ∧ ∀x,monic l x=0→x∈r from this _ _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l h
    have := List.eq_nil_of_length_eq_zero (show l.length=0 by omega)
    subst l
    exact ⟨[],Nat.le_refl _,fun x h=>by rw [monic] at h;grind⟩
  | succ n ih =>
    intro l h
    by_cases k:∃x,monic l x=0
    · obtain ⟨x,ax⟩ := k
      cases l with
      | nil=>rw [monic] at ax;grind
      | cons c l=>
        rw [List.length_cons] at h
        obtain ⟨r,w,q⟩ := ih (quotient x l) (by rw [quotient_length];omega)
        rw [quotient_length] at w
        refine ⟨x::r,by simp;omega,?_⟩
        intro y hy
        by_cases g:y=x
        · simp [g]
        have t := divide x y c l
        exact List.mem_cons_of_mem _ (q _ (by grind))
    exact ⟨[],Nat.zero_le _,fun x h=>False.elim (k ⟨_,h⟩)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem represent (s:Base S) (q:Span S (powers x m) y) :
    ∃l:List K,(∀i∈l,S i) ∧ monic l x=x^m-y := by
  induction m generalizing y with
  | zero =>
    have z := span_empty q
    exact ⟨[],by simp,by rw [monic,z,Semiring.pow_zero];grind⟩
  | succ m ih =>
    obtain ⟨c,b,u,g,rfl⟩ := const_term s q
    obtain ⟨l,p,k⟩ := ih g
    exact ⟨c::l,fun i e=>by rcases List.mem_cons.mp e with rfl|e;exact b;exact p _ e,
      by rw [monic,k,Semiring.pow_succ];grind⟩


theorem invpositive (d:0<x) : 0<x⁻¹ := by
  apply Classical.byContradiction
  intro no
  have := Field.inv_mul_cancel (show x≠0 by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show x⁻¹≤0 by grind) (Std.le_of_lt d)
  grind

theorem invsmall (d:0<x) (h:x⁻¹<y) : y⁻¹<x := by
  have s:=invpositive d
  have t : 0<y := by grind
  have u:=Field.inv_mul_cancel (show y≠0 by grind)
  have v:=Field.inv_mul_cancel (show x≠0 by grind)
  have a:=OrderedRing.mul_lt_mul_of_pos_right h d
  apply Classical.byContradiction
  intro no
  have := OrderedRing.mul_le_mul_of_nonneg_right (show x≤y⁻¹ by grind) (Std.le_of_lt t)
  grind

theorem infinitesimal (cp:Supremum K) (b:Base S) (d:0<x) :
    ∃s:K,S s ∧ 0<s ∧ s<x := by
  apply Classical.byContradiction
  intro no
  have h : ∀s,S s→s≤x⁻¹ := by
    intro s a
    apply Classical.byContradiction
    intro k
    have px:=invpositive d
    have t : 0<s := by grind
    exact no ⟨s⁻¹,b.inv a (by grind),invpositive t,invsmall d (by grind)⟩
  obtain ⟨u,e,l⟩ := cp S ⟨0,b.zero⟩ ⟨_,h⟩
  have := l (u-1) (fun z hz=>by have := e _ (b.add hz b.one);grind)
  grind

theorem between (cp:Supremum K) (b:Base S) (d:x<y) :
    ∃s:K,S s ∧ x<s ∧ s<y := by
  obtain ⟨h,sub,p,w⟩ := infinitesimal cp b (x:=y-x) (by grind)
  have exists0 : ∃s:K, S s ∧ s ≤ x := by
    by_cases t:0≤x
    · exact ⟨0,b.zero,t⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨u,e,l⟩ := cp S ⟨0,b.zero⟩ ⟨0-x,by
      intro s a
      have : ¬0-s≤x := fun c=>no ⟨_,b.sub b.zero a,c⟩
      grind⟩
    have := l (u-1) (fun z hz=>by have := e _ (b.add hz b.one);grind)
    grind
  obtain ⟨u,e,l⟩ := cp (fun z=>S z ∧ z≤x) exists0 ⟨x,fun _ j=>j.2⟩
  apply Classical.byContradiction
  intro no
  have := l (u-h) (by
    intro t a
    have m : t+h≤x := by
      have : ¬x<t+h := fun k=>no ⟨t+h,b.add a.1 sub,k,by have := a.2;grind⟩
      grind
    have := e _ ⟨b.add a.1 sub,m⟩
    grind)
  grind

theorem pinpoint (cp:Supremum K) (b:Base S) (l:List K) (x:K) :
    ∃u v,S u ∧ S v ∧ u<x ∧ x<v ∧ ∀z∈l,u≤z→z≤v→z=x := by
  induction l with
  | nil =>
    obtain ⟨u,s,_,w⟩ := between cp b (show x-1<x by grind)
    obtain ⟨v,t,q,_⟩ := between cp b (show x<x+1 by grind)
    exact ⟨u,v,s,t,w,q,by simp⟩
  | cons c l ih =>
    obtain ⟨u,v,s,t,w,q,z⟩ := ih
    by_cases m:c<x
    · by_cases d:u≤c
      · obtain ⟨r,f,g,p⟩ := between cp b m
        exact ⟨r,v,f,t,p,q,fun y h a b=>by
          rcases List.mem_cons.mp h with rfl|h;grind;exact z _ h (by grind) b⟩
      exact ⟨u,v,s,t,w,q,fun y h a b=>by
        rcases List.mem_cons.mp h with rfl|h;grind;exact z _ h a b⟩
    by_cases i:x<c ∧ c≤v
    · obtain ⟨r,f,g,p⟩ := between cp b i.1
      exact ⟨u,r,s,f,w,g,fun y h a b=>by
        rcases List.mem_cons.mp h with rfl|h;grind;exact z _ h a (by grind)⟩
    exact ⟨u,v,s,t,w,q,fun y h a b=>by
      rcases List.mem_cons.mp h with rfl|h;grind;exact z _ h a b⟩


theorem isolated (cp:Supremum K) (b:Base S) (d:Dep S x) :
    ∃(l:List K) (u v:K),(∀a∈l,S a) ∧ S u ∧ S v ∧ u<x ∧ x<v ∧ monic l x=0 ∧
      ∀z:K,u≤z→z≤v→monic l z=0→z=x := by
  obtain ⟨_,h⟩ := d
  obtain ⟨l,a,m⟩ := represent b h
  obtain ⟨r,_,g⟩ := root_list l
  obtain ⟨u,v,p,q,s,t,w⟩ := pinpoint cp b r x
  exact ⟨l,u,v,a,p,q,s,t,by grind,fun _ a c d=>w _ (g _ d) a c⟩

end
end Aperture101.Meridian

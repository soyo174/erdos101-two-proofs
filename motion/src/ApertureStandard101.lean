import ApertureCloud101
/- Ordinary ordered-field limits give a residue.  No completeness axiom
   and no boundedness assumptions on unrelated coordinates are used. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


variable {A : Ultra} [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {x y : Nat→K} {a b t : K} {u v : Cloud A K}


def Follows (A : Ultra) (x : Nat→K) (a : K) :=
  ∀d:K,0<d→A.p (fun n=>Box d (x n-a))

def Shadow (A : Ultra) (u : Cloud A K) (a : K) :=
  ∃x:Nat→K, mk A x=u ∧ Follows A x a

theorem same_limit (h : Follows A x a) (g : Follows A y b) (e : mk A x=mk A y) :
    a=b := by
  have le (r s : K) (f g : Nat→K) (i : Follows A f r) (j : Follows A g s)
      (t : mk A f=mk A g) : r≤s := by
    apply Classical.byContradiction
    intro no
    obtain ⟨d,dp,q⟩ := scale_down (w:=3) (t:=r-s) (by grind) (by grind)
    obtain ⟨n,u,v,b⟩ := Ultra.exists_at (A.both (i d dp) (A.both (j d dp)
      ((agree_iff A _ _).mp t)))
    unfold Box at u v;grind
  have := le _ _ _ _ h g e
  have := le _ _ _ _ g h e.symm
  grind

theorem Follows.fixed (A : Ultra) (a : K) : Follows A (fun _=>a) a :=
  fun _ _=>A.all (fun _=>by unfold Box;grind)

theorem Follows.sub (h : Follows A x a) (g : Follows A y b) :
    Follows A (fun n=>x n-y n) (a-b) := by
  intro w p
  obtain ⟨d,dp,d2⟩ := scale_down (w:=2) (by grind) p
  apply A.more (A.both (h d dp) (g d dp))
  intro i h'
  unfold Box at *;grind

theorem Follows.prod (h : Follows A x a) (g : Follows A y b) :
    Follows A (fun n=>x n*y n) (a*b) := by
  intro w p
  obtain ⟨c,cp,ca,cb⟩ := cap a b
  obtain ⟨d,dp,d2⟩ := scale_down (w:=2*c+1) (by grind) p
  obtain ⟨t,tp,td,t1⟩ := small dp OrderedRing.zero_lt_one
  apply A.more (A.both (h t tp) (g t tp))
  intro i h'
  have f := (h'.1.widen td).prod (show Box (c+1) (y i) by unfold Box at *;grind)
  have q := (h'.2.widen td).prod ca
  unfold Box at *;grind

theorem Follows.pos_inv (h : Follows A x a) (pa : 0<a) :
    Follows A (fun n=>(x n)⁻¹) a⁻¹ := by
  intro w p
  obtain ⟨d,dp,d2⟩ := scale_down (w:=2) (by grind) pa
  have wp := OrderedRing.mul_pos p pa
  apply A.more (A.both (h d dp) (h (w*a*d) (OrderedRing.mul_pos wp dp)))
  intro n t
  have ge : d≤x n := by have := t.1;unfold Box at *;grind
  have px : 0<x n := by grind
  have ex := OrderedRing.mul_le_mul_of_nonneg_left ge (Std.le_of_lt wp)
  have u : ((x n)⁻¹-a⁻¹)*(a*x n)=a-x n := by grind
  have ax := OrderedRing.mul_pos pa px
  have lo := t.2
  unfold Box at lo ⊢
  constructor
  · apply Variation.drop_right ax;grind
  · apply Variation.drop_right ax;grind

theorem Follows.inv (h : Follows A x a) (ne : a≠0) :
    Follows A (fun n=>(x n)⁻¹) a⁻¹ := by
  by_cases lp : 0<a
  · exact h.pos_inv lp
  have t := (Follows.fixed A 0).sub h
  have f := (Follows.fixed A 0).sub (t.pos_inv (by grind))
  rw [show (fun n=> (0:K)-(0-x n)⁻¹)=(fun n=>(x n)⁻¹) by funext n;grind,
      show (0:K)-(0-a)⁻¹=a⁻¹ by grind] at f
  exact f


def reduction (A : Ultra) (K : Type) [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] :
    Residue (Cloud A K) K where
  good := Shadow A
  zero := ⟨_,rfl,Follows.fixed A 0⟩
  one := ⟨_,rfl,Follows.fixed A 1⟩
  uni := by
    rintro _ _ _ ⟨_,h,g⟩ ⟨_,k,i⟩
    exact same_limit g i (h.trans k.symm)
  sub := by
    rintro _ _ _ _ ⟨_,rfl,p⟩ ⟨_,rfl,q⟩
    exact ⟨_,rfl,p.sub q⟩
  mul := by
    rintro _ _ _ _ ⟨_,rfl,p⟩ ⟨_,rfl,q⟩
    exact ⟨_,rfl,p.prod q⟩
  inv := by
    rintro _ _ ⟨_,rfl,p⟩ e
    exact ⟨_,rfl,p.inv e⟩

theorem clean (A : Ultra) (S : K→Prop) : (reduction A K).Clean (Ground A S) S := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,h,⟨_,rfl,Follows.fixed A x⟩,fun e=>by rw [e];rfl⟩

theorem bounded (cp : Supremum K) (small : A.p (fun n=>Box t (x n))) :
    ∃a:K,Follows A x a := by
  let L := fun u:K=>A.p (fun n=>u≤x n)
  have p : L (-t) := A.more small (fun _ h=>h.1)
  have lamp (u : K) (a : L u) : u≤t := by
    obtain ⟨_,v,w⟩ := Ultra.exists_at (A.both a small)
    unfold Box at *;grind
  obtain ⟨a,h,g⟩ := cp L ⟨_,p⟩ ⟨_,lamp⟩
  refine ⟨a,?_⟩
  intro d hd
  have left : L (a-d) := by
    rcases A.side (fun n=>a-d≤x n) with i|i
    · exact i
    · have e (u : K) (hu : L u) : u≤a-d := by
        obtain ⟨_,v,w⟩ := Ultra.exists_at (A.both hu i)
        grind
      have := g _ e;grind
  have right : A.p (fun n=>x n≤a+d) := by
    rcases A.side (fun n=>x n≤a+d) with i|i
    · exact i
    · have e : L (a+d) := A.more i (fun _ v=>by grind)
      have := h _ e;grind
  exact A.more (A.both left right) (fun _ v=>by unfold Box;grind)

end
end Aperture101.Germ

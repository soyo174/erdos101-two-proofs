import ApertureStencil101
/- Cut prices for univariate real polynomial signs, including repeated roots and null fibres. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

def RayPoly (d:Nat) (f:K→K) := ∃c:Nat→K,∀t:K,f t=stripe d c t

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_diff (k:Nat) (a b:Nat→K) (z:K) :
    stripe k (fun j=>a j-b j) z=stripe k a z-stripe k b z:=by
  induction k generalizing a b with
  | zero=>simp only [stripe];grind
  | succ k ih=>
    simp only [stripe]
    have q:=ih (fun j=>a (j+1)) (fun j=>b (j+1))
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem RayPoly.sub (g:RayPoly k f₀) (h:RayPoly k g₀) :
    RayPoly k (fun t=>f₀ t-g₀ t):=by
  obtain ⟨a,p⟩:=g
  obtain ⟨b,q⟩:=h
  exact ⟨fun i=>a i-b i,fun t=>by simp only [p,q,stripe_diff]⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_scale (k:Nat) (c:K) (a:Nat→K) (z:K) :
    stripe k (fun j=>c*a j) z=c*stripe k a z:=by
  induction k generalizing a with
  | zero=>simp only [stripe];grind
  | succ k ih=>
    simp only [stripe]
    have q:=ih (fun j=>a (j+1))
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem RayPoly.scale (g:RayPoly k f₀) (c:K) :
    RayPoly k (fun t=>c*f₀ t):=by
  obtain ⟨a,p⟩:=g
  exact ⟨fun j=>c*a j,fun t=>by simp only [p,stripe_scale]⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_single (h:j₀<k) (p:K) (z:K) :
    stripe k (fun j=>if j=j₀ then p else 0) z=p*z^j₀:=by
  induction k generalizing j₀ with
  | zero=>omega
  | succ k ih=>
    cases j₀ with
    | zero=>
      rw [stripe,stripe_zero (by intros;simp),Semiring.pow_zero]
      simp
      <;> grind
    | succ j=>
      rw [stripe,Semiring.pow_succ]
      simp only [Nat.succ.injEq,Nat.zero_ne_add_one,if_false]
      rw [ih (by omega)]
      grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem from_degree {I:Type} {B:(I→K)→Prop} {f:I→K→K}
    (d:Degree B k f) (i:I) : RayPoly k (f i):=by
  induction d with
  | zero=>exact ⟨fun _=>0,fun z=> (stripe_zero (by simp) z).symm⟩
  | @pow r j _ p=>exact ⟨fun n=>if n=j then r i else 0,fun z=>(stripe_single p _ z).symm⟩
  | sub _ _ a b=>exact a.sub b

def profile (L:Nat→K) (d:Nat) (a b:K):=
  ∀i<d,(a≤L i ↔ b≤L i) ∧ (a<L i ↔ b<L i)

theorem RayPoly.mark (cp:Supremum K) (g:RayPoly k f₀) :
    ∃L:Nat→K,∀a b:K,profile L k a b →(f₀ a≤0 ↔ f₀ b≤0):=by
  obtain ⟨c,p⟩:=g
  by_cases h:∃i<k,c i≠0
  · obtain ⟨l,r,z⟩:=few_roots h
    let L:=fun i:Nat=>l[i]?.getD 0
    have live (x:K) (q:f₀ x=0):∃i<k,L i=x:=by
      rw [p] at q
      obtain ⟨i,m,v⟩:=List.mem_iff_getElem.mp (z _ q)
      exact ⟨i,by omega,by simp [L,m,v]⟩
    have lin :∀y, Regular free f₀ y:=by
      intro y u m
      simp only [p]
      exact stripe_limit (F:=fun _=>c) (fun _ _=>Follows.fixed _ _) m
    have up (x y:K) (b:profile L k x y) (o:x<y) : f₀ x≤0 ↔ f₀ y≤0:=by
      have exc (z:K) (a:x≤z) (c:z≤y):f₀ z≠0:=by
        intro zz
        obtain ⟨i,g,q⟩:=live z zz
        have t:=b i g
        grind
      have m:=exc x (Std.le_refl _) (by grind)
      have n:=exc y (by grind) (Std.le_refl _)
      apply Classical.byContradiction
      intro no
      obtain ⟨t,u,h⟩:=Array101.Bend.jump cp lin o (by unfold Array101.Bend.Sign;grind) m n
      exact exc t (Std.le_of_lt u.1) (Std.le_of_lt u.2) h
    refine ⟨L,?_⟩
    intro a b q
    by_cases e:a=b
    · rw [e]
    by_cases w:a<b
    · exact up _ _ q w
    exact (up b a (fun i g=>⟨(q i g).1.symm,(q i g).2.symm⟩) (by grind)).symm
  have z (i:Nat) (a:i<k) : c i=0:=Classical.byContradiction fun b=>h ⟨i,a,b⟩
  exact ⟨fun _=>0,fun _ _ _=>by rw [p,p,stripe_zero z,stripe_zero z]⟩

end
end Aperture101.Glint

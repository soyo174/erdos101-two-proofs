import ApertureSettling101
/- All field expressions of a bounded finite stage, with bounded reciprocal results. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

def ore (S:K→Prop) (J:Nat→List K) (s:List K) : Nat → K→Prop
  | 0 => fun x=> x=0 ∨ x=1 ∨ x∈s
  | n+1 => fun x=>
    let P:=ore S J s n
    P x ∨ x∈Net.part (collected J n) S ∨
    binary (· - ·) P P x ∨ binary (· * ·) P P x ∨ invert (n:K) P x

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stage (h:m≤n) : Below (ore S J s m) (ore S J s n):=by
  intro x a
  induction h with
  | refl=>exact a
  | step _ ih=>exact .inl ih

theorem settled_ore (cp:Supremum K) (p:Pilots A L s) (J:Nat→List K) (S:K→Prop)
    (k:Nat) : Settles A (fun n=>ore S J (L n) k) (ore S J s k):=by
  induction k with
  | zero=>
    exact (single (Follows.fixed A 0)).union ((single (Follows.fixed A 1)).union p)
  | succ n ih=>
    exact ih.union ((show Settles A _ _ from pilots A (Net.part (collected J n) S)).union
      ((ih.operation ih (op:=fun x y=>x-y) (fun {_ _ _ _} a b=>a.sub b)).union
        ((ih.operation ih (op:=fun x y=>x*y) (fun {_ _ _ _} a b=>a.prod b)).union (ih.inv cp (n:K)))))

theorem ore_correct (h:ore S J s n x) : Gen S s x:=by
  have u:=Gen.base S s
  induction n generalizing x with
  | zero=>
    rcases h with rfl|rfl|p
    · exact u.zero
    · exact u.one
    exact Gen.has S p
  | succ n ih=>
    rcases h with a|b|⟨x,y,h,t,rfl⟩|⟨x,y,h,t,rfl⟩|⟨_,z,j,c⟩
    · exact ih a
    · exact Gen.sub S _ (Net.mem.mp b).2
    · exact u.sub (ih h) (ih t)
    · exact u.mul (ih h) (ih t)
    have e:z≠0:=by grind
    have w:x=z⁻¹:=by have:=Field.mul_inv_cancel e;grind
    rw [w];exact u.inv (ih j) e

def eventual (S:K→Prop) (J:Nat→List K) (s:List K) (x:K):=∃n:Nat, ore S J s n x

theorem full (cp:Supremum K) (J:Nat→List K) (S:K→Prop) (s:List K):Base (eventual S J s):=by
  refine ⟨⟨0,.inl rfl⟩,⟨0,.inr (.inl rfl)⟩,?_,?_,?_⟩
  · rintro x y ⟨i,a⟩ ⟨j,b⟩
    exact ⟨i+j+1,.inr (.inr (.inl ⟨x,y,stage (by omega:i≤i+j) a,
      stage (by omega:j≤i+j) b,rfl⟩))⟩
  · rintro x y ⟨i,a⟩ ⟨j,b⟩
    exact ⟨i+j+1,.inr (.inr (.inr (.inl ⟨x,y,stage (by omega:i≤i+j) a,
      stage (by omega:j≤i+j) b,rfl⟩)))⟩
  rintro x ⟨n,u⟩ h
  obtain ⟨i,a⟩:=Sundial.arch cp x⁻¹
  obtain ⟨j,b⟩:=Sundial.arch cp (-x⁻¹)
  have e:Box ((n+i+j:Nat):K) x⁻¹:=by
    have :=(OrderedRing.natCast_nonneg (a:=i):0≤(i:K))
    have :=(OrderedRing.natCast_nonneg (a:=j):0≤(j:K))
    have :=(OrderedRing.natCast_nonneg (a:=n):0≤(n:K))
    rw [Semiring.natCast_add,Semiring.natCast_add]
    unfold Box;grind
  exact ⟨n+i+j+1,.inr (.inr (.inr (.inr ⟨e,x,stage (by omega:n≤n+i+j) u,
    Field.inv_mul_cancel h⟩)))⟩

theorem has_ore (cp:Supremum K) (p:Listed S J) (h:Gen S s x) :
    ∃n:Nat, ore S J s n x:=by
  refine h _ (full cp J S s) ?_ (fun y b=>⟨0,.inr (.inr b)⟩)
  intro y b
  obtain ⟨n,q⟩:=inventory p b
  exact ⟨n+1,.inr (.inl (Net.mem.mpr ⟨q n (Nat.le_refl _),b⟩))⟩

end
end Aperture101.Dial

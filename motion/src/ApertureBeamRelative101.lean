import ApertureBeamUnion101
/- An elementary Krull lemma: every valuation ring on a subfield extends to the ambient field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Extension
variable {O I:K→Prop}


structure PlaceOn (S O:K→Prop) : Prop where
  sub:Below O S
  zero:O 0
  one:O 1
  add:∀{x y},O x→O y→O (x+y)
  mul:∀{x y},O x→O y→O (x*y)
  total:∀{x},S x→O x ∨ O x⁻¹

def Small (O:K→Prop) (x:K):Prop:=O x ∧ (x=0 ∨ ¬O x⁻¹)

theorem PlaceOn.neg (a:PlaceOn S O) (b:Base S) : O (0-1):=by
  rcases a.total (b.sub b.zero b.one) with h|h
  · exact h
  have j:((0:K)-1)⁻¹=0-1:=by grind
  rwa [j] at h

theorem PlaceOn.act (a:PlaceOn S O) (m:O x) (n:Small O y) : Small O (x*y):=by
  refine ⟨a.mul m n.1,?_⟩
  by_cases h:x*y=0
  · exact .inl h
  right
  intro w
  have j:y≠0:=by grind
  have t:y⁻¹=x*(x*y)⁻¹:=by grind
  exact n.2.resolve_left j (t ▸ a.mul m w)

theorem PlaceOn.sum (a:PlaceOn S O) (b:Base S) (m:Small O x) (n:Small O y) :
    Small O (x+y):=by
  by_cases p:x=0
  · rw [p,show (0:K)+y=y by grind];exact n
  by_cases r:y=0
  · rw [r,Semiring.add_zero];exact m
  rcases a.total (b.mul (a.sub m.1) (b.inv (a.sub n.1) r)) with h|h
  · have e:x+y=(1+x*y⁻¹)*y:=by grind
    rw [e]
    exact a.act (a.add a.one h) n
  have e:x+y=(1+(x*y⁻¹)⁻¹)*x:=by grind
  rw [e]
  exact a.act (a.add a.one h) m

theorem PlaceOn.cone (a:PlaceOn S O) (b:Base S) : Cone O (Small O):=by
  refine ⟨⟨a.zero,Or.inl rfl⟩,?_,fun m n=>a.sum b m n,fun m n=>a.act m.1 n,fun m n=>a.act m n⟩
  intro h
  exact h.2.resolve_left (by grind) (by rw [show (1:K)⁻¹=1 by grind];exact a.one)

theorem PlaceOn.extend (a:PlaceOn S O) (b:Base S) :
    ∃P:K→Prop,Place P ∧ Below O P ∧ ∀x,S x→P x→O x:=by
  obtain ⟨I,c,w,h⟩:=(a.cone b).top
  refine ⟨Stable I,h.place c (a.neg b),fun _ m _ j=>c.act m j,?_⟩
  intro x m p
  apply Classical.byContradiction
  intro u
  have n:x≠0:=by intro e;exact u (e ▸ a.zero)
  have o:Small O x⁻¹:=by
    refine ⟨(a.total m).resolve_left u,Or.inr ?_⟩
    rwa [show (x⁻¹)⁻¹=x by grind]
  have j:=p _ (w o)
  rw [Field.mul_inv_cancel n] at j
  exact c.forbids j

theorem LocalUnit.relative (a:LocalUnit l x) (v:PlaceOn S O) (b:Base S)
    (m:∀i∈l,S i) (h:Good O l) : Native O x:=by
  obtain ⟨P,p,w,c⟩:=v.extend b
  have j:=a.2.2 P p (fun i z=>⟨w (h _ z).1,fun n=>w ((h _ z).2 n)⟩)
  have y:S x:=a.1 S b (by
    intro z r
    exact r S b (fun _ i=>False.elim i) (fun _ u=>False.elim (List.not_mem_nil u))) m
  exact ⟨j.1,c x y j.2.1,c _ (b.inv y j.1) j.2.2⟩

theorem LocalUnit.generated (a:LocalUnit l x) (v:PlaceOn (Gen (Ground K) l) O)
    (h:Good O l) : Native O x :=
  a.relative v (Gen.base ..) (fun _ m _ _ _ k=>k _ m) h

end Beacon
end
end Aperture101.Motion

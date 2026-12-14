import ApertureBeamCone101
/- Extending a nonunital cone to a valuation ring by the same choice principle used for linear projections. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
namespace Extension
variable {O I J W:K→Prop}


def Peak (O I:K→Prop):Prop:=∀J,Cone O J→Below I J→Below J I

theorem Cone.top (b:Cone O I) : ∃J,Cone O J ∧ Below I J ∧ Peak O J:=by
  let A:Type:={J:K→Prop // Cone O J ∧ Below I J}
  let low:A→A→Prop:=fun x y=>Below x.val y.val
  let bot:A:=⟨I,b,fun _ i=>i⟩
  have same:∀x:A,low x x:=fun _ _ h=>h
  have antisym:∀{x y:A},low x y→low y x→x=y:=
    fun h g=>Subtype.ext (funext fun p=>propext ⟨@h p,@g p⟩)
  have bounds:∀C:A→Prop,∃p:A,Chain low C→
      (∀x,C x→low x p) ∧ ∀x,(∀y,C y→low y x)→low p x:=by
    intro C
    by_cases k:Chain low C
    · let R:K→Prop:=fun z=>I z ∨ ∃j:A,C j ∧ j.val z
      have joint:∀x y,R x→R y→∃j:A,(∀z,j.val z→R z)∧j.val x∧j.val y:=by
        rintro x y (p|⟨i,a,r⟩) (q|⟨j,c,t⟩)
        · exact ⟨bot,fun _ v=>.inl v,p,q⟩
        · exact ⟨j,fun _ v=>.inr ⟨_,c,v⟩,j.2.2 p,t⟩
        · exact ⟨i,fun _ v=>.inr ⟨_,a,v⟩,r,i.2.2 q⟩
        rcases k i a j c with z|z
        · exact ⟨j,fun _ v=>.inr ⟨_,c,v⟩,z r,t⟩
        exact ⟨i,fun _ v=>.inr ⟨_,a,v⟩,r,z t⟩
      have v:Cone O R:=by
        refine ⟨.inl b.zero,?_,?_,?_,?_⟩
        · rintro (q|⟨i,_,r⟩)
          · exact b.forbids q
          exact i.2.1.forbids r
        · intro x y p q
          obtain ⟨j,z,r,t⟩:=joint x y p q
          exact z _ (j.2.1.add r t)
        · intro x y p q
          obtain ⟨j,z,r,t⟩:=joint x y p q
          exact z _ (j.2.1.mul r t)
        · intro x y p q
          obtain ⟨j,z,r,_⟩:=joint y y q q
          exact z _ (j.2.1.act p r)
      refine ⟨⟨R,v,fun _ i=>.inl i⟩,fun _=>⟨fun x m _ h=>.inr ⟨x,m,h⟩,?_⟩⟩
      rintro x e u (h|⟨j,z,q⟩)
      · exact x.2.2 h
      exact e j z q
    exact ⟨bot,fun h=>False.elim (k h)⟩
  have grow:∀x:A,∃y:A,low x y ∧ (y=x→∀z,low x z→low z x):=by
    intro x
    by_cases h:∀z,low x z→low z x
    · exact ⟨x,same _,fun _=>h⟩
    apply Classical.byContradiction
    intro no
    exact h fun z i=>Classical.byContradiction fun j=>no ⟨z,i,fun eq=>False.elim (j (eq ▸ same x))⟩
  obtain ⟨upper,r⟩:=Classical.axiomOfChoice bounds
  obtain ⟨step,u⟩:=Classical.axiomOfChoice grow
  obtain ⟨x,h⟩:=Trace.fixed low same (fun {_ _ _} a b=>Below.trans a b) (@antisym) upper step
    (fun C g=>(r C g).1) (fun C g=>(r C g).2) (fun x=>(u x).1)
  exact ⟨x.val,x.2.1,x.2.2,fun J v h₀=>(u x).2 h ⟨J,v,x.2.2.trans h₀⟩ h₀⟩

def Stable (I:K→Prop) (x:K):Prop:=∀y,I y→I (x*y)

theorem Peak.moves (b:Cone O I) (h:Peak O I) (e:¬Expand I z 1):Stable I z:=by
  have r:=h _ (b.enlarge e) (fun _ m=>⟨0,m⟩)
  exact fun y m=>r ((show Expand I z y from ⟨0,m⟩).up b)

theorem Peak.place (b:Cone O I) (h:Peak O I) (neg:O (0-1)):Place (Stable I):=by
  have v:Stable I 0:=by intro y m;rw [Semiring.zero_mul];exact b.zero
  refine ⟨v,?_,?_,?_,?_⟩
  · intro y m;rw [Semiring.one_mul];exact m
  · intro x y i j z m
    rw [Semiring.right_distrib]
    exact b.add (i z m) (j z m)
  · intro x y i j z m
    rw [Semiring.mul_assoc]
    exact i _ (j z m)
  · intro z
    by_cases p:z=0
    · subst z;exact .inl v
    exact (b.either neg p).imp (h.moves b) (h.moves b)

end Extension
end Beacon
end
end Aperture101.Motion

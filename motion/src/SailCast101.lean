import SailOrbit101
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

open Array101.Abel.Palette Array101.Bend Aperture101.Sundial
variable {F G:Abel.Palette.Task K} {U Ux Y:K→K→K} {x₁ x₂ y₁ y₂ z₁ z₂:K}
    {a b c:K} {P:Form K} {S:K→Prop}

def Casts (k:Nat) (F G:Abel.Palette.Task K) :=
  ∀u:Role→K,Focus F (u .A) (u .B) (u .C) (u .D) →
    Focus G (u (spinRole k .A)) (u (spinRole k .B)) (u (spinRole k .C)) (u (spinRole k .D))

theorem Casts.bent (v:Casts k F G) (h:Curved G)
    (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K) : Avoid V F := by
  apply Classical.byContradiction
  intro no
  obtain ⟨D,B,flow⟩:=surge no
  obtain ⟨J,jp,win⟩:=spray cp flow
  obtain ⟨M,ban⟩:=no_curve law bar cp jp (B:K) k
  obtain ⟨t,x,y,w,X,Y,W,big,p⟩:=win 1 M (by decide)
  refine ban big (tide p) h ?_
  intro e he
  have ok:free.p (fun n=>shinesOn (blur F) n (X n) (W n) e):=
    free.more p.native_chart fun _ ⟨_,_,_,j⟩=>j e he
  exact v (fun r=>x (name r e)) (centre cp ok ((tide p).axis _ he))

theorem Casts.flat (v:Casts k F G) (pl:Plane A P x₁ x₂ y₁ y₂ z₁ z₂ U Ux Y)
    (cp:Supremum K) (oa:Interior x₁ x₂ a) (ob:Interior y₁ y₂ b)
    (law:Abel.NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (i:InsidePlane G P x₁ x₂ y₁ y₂ z₁ z₂) :
    Avoid V F := by
  refine Triangle.avoid (k:=k) (f:=liftX U a b) (g:=liftY U a b) (h:=liftZ U Y a b)
    ?_ cg law bar cp
  have u:=fun a ha=>i _ _ _ _ (v a ha)
  constructor
  · intro j t
    obtain ⟨hx,hy,hz,h⟩:=u j t
    rw [pl.unique _ _ _ hx hy hz h]
    exact plus_row pl cp oa ob hx hz
  · exact fun m n p q=>liftX_one pl cp oa ob (u m p).1 (u n q).1
  · exact fun m n p q=>liftY_one pl cp oa ob (u m p).2.1 (u n q).2.1
  exact fun m n p q=>liftZ_one pl cp oa ob (u m p).2.2.1 (u n q).2.2.1

theorem orbit (cp:Supremum K) (law:Abel.NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (s₀:S 0) (s₁:S 1) (h:Defined S P) (root:P.at3 a b c=0)
    (hx:P.der .x a b c≠0) (hy:P.der .y a b c≠0) (hz:P.der .z a b c≠0)
    (pr:Principal S P a b c) :
    ∃ δ:K,0<δ ∧ ∀G:Abel.Palette.Task K,
      (∀u v w d,Focus G u v w d → Box δ (u-a) ∧ Box δ (v-b) ∧ Box δ (w-c) ∧ P.at3 u v w=0) →
      ∀{F:Abel.Palette.Task K} {k:Nat},Casts k F G → Avoid V F := by
  by_cases flat:P.twist a b c=0
  · obtain ⟨ε,η,U,Ux,Y,ep,np,le,m⟩ := Form.plane free cp s₀ s₁ h root hx hy hz pr flat
    obtain ⟨δ,pd,e⟩ := scale_down (w:=2) (by grind) np
    refine ⟨δ,pd,?_⟩
    intro G q F k v
    apply v.flat m cp (Inside.center np) (Inside.center ep) law bar cg
    intro u l w d i
    obtain ⟨i,j,k,t⟩ := q u l w d i
    exact ⟨interior_box i (by grind),interior_box j (by grind),interior_box k (by grind),t⟩
  obtain ⟨δ,g,m⟩ := Form.bent cp hx hy hz flat
  refine ⟨δ,g,?_⟩
  intro G q F k v
  apply v.bent _ law bar cp
  apply m
  intro u v w d i
  obtain ⟨a,b,c,t⟩ := q u v w d i
  exact ⟨Tube.vars a b c,t⟩

end
end Array101.Sail
#print axioms Array101.Sail.orbit
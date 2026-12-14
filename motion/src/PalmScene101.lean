import PalmLens101
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian
open CapVal101 CapViewAD101 Array101.Hol
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V E K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s : List V} {t : List E} {r:Row V E} {x y : V → K} {z : E → K×K}
  {X Y : Nat→V→K} {W : Nat→E→K×K} {R : K} {N D I J : Nat} {i j : Role}


theorem Sample.scene (cp:Supremum K) (g:Sample A r t x X Y W) (l:1<t.length) :
    ∃y z p k,Scene A r t x y X Y W z p k:=by
  obtain ⟨z,p,k,n,u⟩:=g.normalized cp l
  have lift (v:V):∃y:K,∀e∈t,Hit r e v→y=(z e).1*x v+(z e).2:=by
    by_cases m:∃e∈t,Hit r e v
    · obtain ⟨e,hv,m⟩:=m
      refine ⟨(z e).1*x v+(z e).2,?_⟩
      intro f hf q
      apply same_limit (follows_add ((n e hv).1.prod (g.slope _ hv v m)) (n e hv).2)
        (follows_add ((n f hf).1.prod (g.slope _ hf v q)) (n f hf).2)
      apply (agree_iff ..).mpr
      refine A.more (A.both (g.track _ hv v m) (g.track _ hf v q)) ?_
      intro r h
      unfold On at h
      grind
    exact ⟨0,fun e a h=>(m ⟨_,a,h⟩).elim⟩
  obtain ⟨y,h⟩:=Classical.axiomOfChoice lift
  exact ⟨y,z,p,k,g,⟨g.nd,g.ac,g.bd,lane g.gap,fun e i v j=>h v e i j,u⟩,n⟩

omit [OrderedRing K] in
theorem Geometry.covers_mass (g:Geometry r t x y z) : (board r t z).CoversMass:=by
  obtain ⟨a,b,c,d⟩:=g.order.covers
  constructor
  · intro i _
    simp only [board,rent,supported a,supported c]
    exact capacity (g.nd.sublist sub) (fun _ h _ q=>g.ac _ (sub.subset h) _ (sub.subset q))
  · intro i _
    simp only [board,rent,supported b,supported d]
    exact capacity (g.nd.sublist sub) (fun _ h _ q=>g.bd _ (sub.subset h) _ (sub.subset q))

def parts {H:Type} (t:List E) (w:E→H) (i:H):=(block t w i).length
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Geometry.slot_bound (_g:Geometry r t x y z) (i:K×K): (block t z i).length≤parts t z i:=
  Nat.le_refl _

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [Field K] in
theorem ambient {w:E→K×K} (g:Aperture101.Ground r s t) : (board r t w).value≤6*s.length^2:=by
  have h (f:E→V) (m:∀e∈t,f e∈s):(bank t f).length≤s.length:=by
    refine (nodup _ _).length_le_of_subset ?_
    intro v q
    obtain ⟨e,p,rfl⟩:=bank_in.mp q
    exact m _ p
  have a:=h r.A (fun _ e=>(g _ e).1)
  have b:=h r.B (fun _ e=>(g _ e).2.1)
  have c:=h r.C (fun _ e=>(g _ e).2.2.1)
  have d:=h r.D (fun _ e=>(g _ e).2.2.2)
  have:=Nat.mul_le_mul a b;have:=Nat.mul_le_mul a c;have:=Nat.mul_le_mul a d
  have:=Nat.mul_le_mul b c;have:=Nat.mul_le_mul b d;have:=Nat.mul_le_mul c d
  simp only [Partition.value,board,ledger,Nat.pow_two];omega

abbrev Trait (V E K:Type):=List E→(V→K)→(Nat→V→K)→(Nat→V→K)→(Nat→E→K×K)→Prop
def ClosedTrait (P:Trait V E K) :=
  ∀t x X Y Z,P t x X Y Z→∀u:List E,u.Sublist t→P u x X Y Z
def supply (A:Ultra) (r:Row V E) (P:Trait V E K) : Family := fun a b c d n=>
  ∃t x X Y Z,Sample A r t x X Y Z ∧ P t x X Y Z ∧ (bank t r.A).length=a ∧
    (bank t r.B).length=b ∧ (bank t r.C).length=c ∧ (bank t r.D).length=d ∧ t.length=n
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [LT K] in
theorem closed_remain (R:K) (i j:Role):ClosedTrait (remain (V:=V) R i j):=by
  rintro t x X Y Z ⟨fix,s,a,b,c,g⟩ u m
  exact ⟨fun _ e _ f=>fix _ (m.subset e) _ (m.subset f),s,a,b,c,g.restrict m⟩


end
end Array101.OrderCut
#print axioms Array101.OrderCut.Sample.scene

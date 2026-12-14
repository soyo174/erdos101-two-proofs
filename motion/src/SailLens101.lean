import SailCast101
import ApertureLens101
namespace Array101.Sail
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian Array101.Bend
open Aperture101.Drift Aperture101.Trace Aperture101.Sundial
open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {a b c r x y z t:K} {v:Role→K} {k:Nat} {P:Form K} {S:K→Prop}

def realBox (k:Nat) (P:Form K) (a b c r:K) : Relation K :=
  fun α β γ δ =>
    let u:Quad K:=⟨α,β,γ,δ⟩
    let x:=pick k .A u
    let y:=pick k .B u
    let z:=pick k .C u
    Box r (x-a) ∧ Box r (y-b) ∧ Box r (z-c) ∧ P.at3 x y z=0

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem turn (v:Role→K) (i:Role) (k:Nat) :
    pick k i ⟨v .A,v .B,v .C,v .D⟩ = v (spinRole k i) := by
  unfold pick
  cases spinRole k i <;> rfl

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem incident_iff :
    incident (realBox k P a b c r) v ↔
      Box r (v (spinRole k .A)-a) ∧ Box r (v (spinRole k .B)-b) ∧ Box r (v (spinRole k .C)-c) ∧
      P.at3 (v (spinRole k .A)) (v (spinRole k .B)) (v (spinRole k .C))=0 := by
  simp only [incident,realBox,turn]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem localize (k:Nat) (P:Form K) (a b c r:K) :
    Casts k (Hood (realBox k P a b c r)) (Hood (realBox 0 P a b c r)) := by
  intro v m ε ep
  obtain ⟨δ,p,q,i,j,l,w,⟨i',j',l',w',g,h₁,h₂,h₃,h₄⟩,x,y,z,t⟩:=m ε ep
  let y₀:Quad K:=⟨i,j,l,w⟩
  let y₁:Quad K:=⟨i',j',l',w'⟩
  have h (o:Role) : Box δ (pick k o y₀-pick k o y₁):=by
    unfold pick;cases spinRole k o <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄
  have h' (o:Role) : Box ε (pick k o y₀-v (spinRole k o)):=by
    unfold pick;cases spinRole k o <;> first | exact x | exact y | exact z | exact t
  exact ⟨δ,p,q,_,_,_,_,⟨_,_,_,_,g,h .A,h .B,h .C,h .D⟩,h' .A,h' .B,h' .C,h' .D⟩

theorem actual (cp:Supremum K) (P:Form K) (a b c r:K) :
    ExactRegion (realBox 0 P a b c r) := by
  intro x y z t h
  let H:=realBox 0 P a b c r
  have m (n:Nat) : ∃U:K×K×K×K,H U.1 U.2.1 U.2.2.1 U.2.2.2 ∧
      Box (tiny K n) (U.1-x) ∧ Box (tiny K n) (U.2.1-y) ∧
      Box (tiny K n) (U.2.2.1-z) := by
    obtain ⟨i,j,k,l,p,s,q,v,w⟩:=h _ (tiny_pos K n)
    exact ⟨(i,j,k,l),p,by dsimp only; unfold Box at *; grind⟩
  let U:=fun n=>choose (m n)
  have c₁:Follows free (fun n=>(U n).1) x:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.1))
  have c₂:Follows free (fun n=>(U n).2.1) y:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.2.1))
  have c₃:Follows free (fun n=>(U n).2.2.1) z:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.2.2))
  have k (n:Nat) : H (U n).1 (U n).2.1 (U n).2.2.1 (U n).2.2.2:=(choose_spec (m n)).1
  exact ⟨box_limit c₁ (fun n=>(k n).1),box_limit c₂ (fun n=>(k n).2.1),
    box_limit c₃ (fun n=>(k n).2.2.1),form_limit c₁ c₂ c₃ (fun n=>(k n).2.2.2)⟩

theorem lens (cp:Supremum K) (law:NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (s:Base S) (k:Nat) (i:Free S [v (spinRole k .A),v (spinRole k .B)])
    (j:Free S [v (spinRole k .B),v (spinRole k .C)]) (l:Free S [v (spinRole k .C),v (spinRole k .A)])
    (p:Dep (Gen S [v (spinRole k .A),v (spinRole k .B)]) (v (spinRole k .C))) :
    ∃P:Form K, Defined S P ∧ ∃a b c r:K,S a ∧ S b ∧ S c ∧ S r ∧
      incident (realBox k P a b c r) v ∧ Avoid V (Hood (realBox k P a b c r)) := by
  obtain ⟨P,h,u,z₁,z₂,z₃,pr⟩:=principal_equation cp s i j l p
  obtain ⟨δ,d₀,e⟩:=orbit cp law bar cg s.zero s.one h u z₁ z₂ z₃ pr
  obtain ⟨ε,ep,eq⟩:=scale_down (w:=2) (by grind) d₀
  obtain ⟨r,r₀,rp,rr⟩:=infinitesimal cp s ep
  obtain ⟨a,a₀,fa⟩:=covers cp s rp (v (spinRole k .A))
  obtain ⟨b,b₀,fb⟩:=covers cp s rp (v (spinRole k .B))
  obtain ⟨c,c₀,fc⟩:=covers cp s rp (v (spinRole k .C))
  refine ⟨P,h,a,b,c,r,a₀,b₀,c₀,r₀,incident_iff.mpr ⟨fa,fb,fc,u⟩,e _ ?_ (localize _ _ _ _ _ _)⟩
  intro α β γ κ p
  obtain ⟨h₁,h₂,h₃,f⟩:=near_focus (actual cp _ _ _ _ _) p
  change Box r (α-a) at h₁
  change Box r (β-b) at h₂
  change Box r (γ-c) at h₃
  refine ⟨?_,?_,?_,f⟩ <;> unfold Box at * <;> grind

end
end Array101.Sail
#print axioms Array101.Sail.lens
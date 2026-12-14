import ApertureTree101
import WaveForce101
/- On an expanding chart a nonaffine scalar lift escapes all three prescribed surfaces simultaneously. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


def planar (s:List V) (x y z:V→K):Prop:=
  ∃a b c:K,∀i∈s,z i=a*x i+b*y i+c

def hit3 (m:Nat) (f:Role→ChartCoef K) (k:Nat) (x y z:V→K) (e:Quad V):Prop:=
  ∀i:Role,i≠.D→let a:=pick k i e;script m (f i) [z a,x a,y a]=0

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lead (r:Raw s t g h w' R) (f:Lift t g z₁ c₁ d₁)
    (u v a:K) (cost:s.length^2≤B*count t (leans w' c₁ d₁ u v a)) (p:0<s.length):
    s.length≤B*count s (fun i=>z₁ i=u*g i+v*h i+a):=by
  let P:=fun i=>z₁ i=u*g i+v*h i+a
  have z:count t (leans w' c₁ d₁ u v a)≤count t (full P):=by
    apply count_mono
    rintro e he ⟨b,c⟩ i
    have k:h (name i e)=(w' e).1*g (name i e)+(w' e).2:=by
      apply r.sh _ he
      cases i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]
    unfold P
    rw [f _ he i,b,c,k];grind
  have q:count t (full P)≤count s P ^2:=(sides (slice r P).gr).2.2
  have l:=Nat.le_trans cost (Nat.mul_le_mul_left B (Nat.le_trans z q))
  have a:count s P≤s.length:=List.length_filter_le _ _
  apply Nat.le_of_mul_le_mul_right _ p
  rw [Nat.mul_assoc]
  rw [Nat.pow_two,Nat.pow_two] at l
  exact Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))

theorem anchor_plane (r:Raw s t g h w' R) (f:Lift t g z₁ c₁ d₁)
    (norm:Normed s t g B L) (v₀:1≤L) (u v a:K)
    (cost:s.length^2≤B*count t (leans w' c₁ d₁ u v a)) (p:0<s.length):
    planar s g h z₁:=by
  let z i:=z₁ i-(u*g i+v*h i+a)
  let C e:=c₁ e-(u+v*(w' e).1)
  let D e:=d₁ e-(v*(w' e).2+a)
  have l:Lift t g z C D:=by
    intro e he i
    have k:h (name i e)=(w' e).1*g (name i e)+(w' e).2:=by
      apply r.sh _ he
      cases i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]
    unfold z C D
    rw [f _ he i,k];grind
  have m:=norm.control (C:=0) l _ (lead r f u v a cost p) (by grind)
    (fun q _ h=>by unfold z;rw [h];unfold rad;grind)
  refine ⟨u,v,a,?_⟩
  intro i j
  have k:=m i j
  unfold rad z at k
  grind

theorem plane_thin (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (J D k m:Nat) (rp:0≤R) (jp:0<J) (dp:0<D) :
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y z:V→K} {w:Quad V→K×K}
      {c d:Quad V→K}, Raw s t x y w R → N≤s.length → Strong s t J →
      Lift t x z c d → ¬planar s x y z →
      ∀f:Role→ChartCoef K,(∀i:Role,i≠.D→∃j∈ilist m 3,f i j≠0) →
      D*count t (hit3 m f k x y z)<s.length^2:=by
  obtain ⟨N,Q,p,q,h⟩:=planes law cg bar cp R D k m
  obtain ⟨M,_,L,v,b⟩:=force law cg bar cp R J (D*Q) rp jp (Nat.mul_pos dp q)
  refine ⟨N+M,by omega,?_⟩
  intro s t x y z w c d r sz strong lift np f test
  apply Nat.lt_of_not_ge
  intro g
  let P:=hit3 m f k x y z
  let T:=Array101.Hol.select t P
  have sub:T.Sublist t:=List.filter_sublist
  have a:canopy T k x z c d:=fun e he i=>lift _ (sub.subset he) (spinRole k i)
  have j:cuts3 m f k T x y z:=⟨test,fun e he=>(Array101.Abel.selected.mp he).2⟩
  obtain ⟨u,v',a',d'⟩:=h (r.restrict sub) (by omega) g a j
  apply np
  apply anchor_plane r lift (b (by omega) r strong) v u v' a' _ (by omega)
  rw [Nat.mul_assoc]
  exact Nat.le_trans g (Nat.mul_le_mul_left D (Nat.le_trans d' (Nat.mul_le_mul_left Q (debit sub _))))

/-- Uniform extraction; the expanding subchart is chosen before all lifts and coefficients. -/
theorem lift_window (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D Q k m:Nat) (rp:0≤R) (dp:0<D) (qp:0<Q) :
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length → s.length^2≤D*t.length →
      ∃u:List V,u.Sublist s ∧ ∃l:List (Quad V),l.Sublist t ∧ Raw u l x y w R ∧
        s.length≤2*D*u.length ∧ u.length^2≤2*D*l.length ∧ Strong u l D ∧
        ∀{z:V→K} {c d:Quad V→K}, Lift l x z c d → ¬planar u x y z →
        ∀f:Role→ChartCoef K,(∀i:Role,i≠.D→∃j∈ilist m 3,f i j≠0) →
          Q*count l (hit3 m f k x y z)<l.length:=by
  have a:0<2*D:=Nat.mul_pos (by decide) dp
  obtain ⟨N,p,g⟩:=plane_thin law cg bar cp R D (2*D*Q) k m rp dp (Nat.mul_pos a qp)
  have b:=Nat.mul_pos a p
  refine ⟨_,b,?_⟩
  intro s t x y w r n h
  obtain ⟨u,du,l,dl,c,f,e,m₀⟩:=strong r (by omega) h
  refine ⟨u,du,l,dl,c,f,e,m₀,?_⟩
  intro z c₁ d₁ h₁ h₂ f₁ f₂
  have v:=Nat.lt_of_lt_of_le (g c (Nat.le_of_mul_le_mul_left (Nat.le_trans n f) a)
    m₀ h₁ h₂ f₁ f₂) e
  rw [Nat.mul_assoc] at v
  exact Nat.lt_of_mul_lt_mul_left v

end
end Aperture101.Motion

import ApertureRafter101
/- The preselected first pair has low velocity rank. At least two other roles have high rank. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

open Array101.Swift (Mark Separate High Target)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Wave (Strong)
open Glint
variable {o:Role} {J D:Nat} {R:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {C:∀n,Stage V K R J D m o n}

theorem low (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:(bed C).Thick A):¬High (basis A C) (pts A C o):=by
  intro t
  have f:=position law cg bar cp w o
  apply t
  constructor
  · exact fault_dep (characteristic K) (v:=uu C o) (f:=fun n=>(C n).f) (m:=m) f
      (A.more w.rows (fun n r=>⟨(C _).act₁,((C _).cut _ r).1⟩))
  exact fault_dep (characteristic K) (v:=vv C o) (f:=fun n=>(C n).g) (m:=m) f
    (A.more w.rows (fun n r=>⟨(C _).act₂,((C _).cut _ r).2⟩))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extract_low (i:Role) (h:¬High (basis A C) (pts A C i)):
    ∃r,∀j,r≤j→∃f g:Nat→ChartCoef K,
      often A C (fun n e=>Active j 3 (f n) ∧ Active j 3 (g n) ∧
        oneCut (C n).d j i (C n).x (C n).y (f n) (g n) e):=by
  have p:=Classical.byContradiction (fun v=>h v)
  obtain ⟨m₁,f,a⟩:=fault_of_dep (A:=A) (τ:=(bed C).board) (g:=xx C i)
    (h:=yy C i) (v:=uu C i) p.1
  obtain ⟨m₂,g,b⟩:=fault_of_dep (A:=A) (τ:=(bed C).board) (g:=xx C i)
    (h:=yy C i) (v:=vv C i) p.2
  refine ⟨m₁+m₂,?_⟩
  intro j v
  obtain ⟨f₀,f₁⟩:=enlarge (n:=j) a (by omega)
  obtain ⟨g₀,g₁⟩:=enlarge (n:=j) b (by omega)
  exact ⟨f₀,g₀,A.more (A.both f₁ g₁) (fun _ s=>⟨s.1.1,s.2.1,s.1.2,s.2.2⟩)⟩
def bundle (u v w:I):Role→I
  | .A=>u
  | .B=>v
  | .C=>w
  | .D=>w

theorem three (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:(bed C).Thick A) (k:Nat):
    ¬High (basis A C) (pts A C (spinRole k .A))→
    ¬High (basis A C) (pts A C (spinRole k .B))→
    ¬High (basis A C) (pts A C (spinRole k .C))→False:=by
  intro p q r
  obtain ⟨a,t⟩:=extract_low _ p
  obtain ⟨b,u⟩:=extract_low _ q
  obtain ⟨c,v⟩:=extract_low _ r
  let j:=a+b+c
  obtain ⟨x,y,X⟩:=t j (by unfold j;omega)
  obtain ⟨z,h,Z⟩:=u j (by unfold j;omega)
  obtain ⟨l,s,L⟩:=v j (by unfold j;omega)
  let f (n:Nat):=bundle (x n) (z n) (l n)
  let g (n:Nat):=bundle (y n) (h n) (s n)
  let P (n:Nat) (e:Quad V):=(∀i:Role,i≠.D→Active j 3 (f n i)) ∧
    (∀i:Role,i≠.D→Active j 3 (g n i)) ∧
     cutMotion (C n).d j k (C n).x (C n).y (f n) (g n) e
  have ask:often A C P:=by
    apply A.more (A.both X (A.both Z L))
    intro n u
    refine ⟨?_,?_,?_⟩
    · intro i hi
      cases i
      · exact u.1.1
      · exact u.2.1.1
      · exact u.2.2.1
      exact (hi rfl).elim
    · intro i hi
      cases i
      · exact u.1.2.1
      · exact u.2.1.2.1
      · exact u.2.2.2.1
      exact (hi rfl).elim
    intro i hi
    cases i
    · exact u.1.2.2
    · exact u.2.1.2.2
    · exact u.2.2.2.2
    exact (hi rfl).elim
  apply cannot w ask
  intro B bp
  obtain ⟨N,_,v⟩:=live_route law cg bar cp R J B k j bp
  refine ⟨N,?_⟩
  intro n hn e _ h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ t=>t.2.2)))
    (v hn (C n).raw (C n).strong total (fun _ _=>⟨trivial,trivial⟩) (C n).live
       (C n).ne _ _ h.1 h.2.1)

def orderFour (i j k l:Role):Role→Role
  | .A=>i
  | .B=>j
  | .C=>k
  | .D=>l

def Shuffle (p:Role→Role):Prop:=
  (∀i j:Role,i≠j→p i≠p j) ∧ ∀i,∃j,p j=i

theorem sort (H:Role→Prop) (l:¬H o)
    (t:∀k:Nat,¬H (spinRole k .A)→¬H (spinRole k .B)→¬H (spinRole k .C)→False):
    ∃p:Role→Role,Shuffle p ∧ ¬H (p .A) ∧ H (p .B) ∧ H (p .C):=by
  have a:¬H .A→¬H .B→¬H .C→False:=t 0
  have b:¬H .B→¬H .C→¬H .D→False:=t 1
  have c:¬H .C→¬H .D→¬H .A→False:=t 2
  have d:¬H .D→¬H .A→¬H .B→False:=t 3
  have exist:∃i j k:Role,H i ∧ H j ∧ i≠j ∧ o≠i ∧ o≠j ∧ o≠k ∧ i≠k ∧ j≠k:=by
    cases o
    · by_cases p:H .B
      · by_cases q:H .C
        · exact ⟨.B,.C,.D,p,q,by simp⟩
        exact ⟨.B,.D,.C,p,by grind,by simp⟩
      exact ⟨.C,.D,.B,by grind,by grind,by simp⟩
    · by_cases p:H .A
      · by_cases q:H .C
        · exact ⟨.A,.C,.D,p,q,by simp⟩
        exact ⟨.A,.D,.C,p,by grind,by simp⟩
      exact ⟨.C,.D,.A,by grind,by grind,by simp⟩
    · by_cases p:H .A
      · by_cases q:H .B
        · exact ⟨.A,.B,.D,p,q,by simp⟩
        exact ⟨.A,.D,.B,p,by grind,by simp⟩
      exact ⟨.B,.D,.A,by grind,by grind,by simp⟩
    · by_cases p:H .A
      · by_cases q:H .B
        · exact ⟨.A,.B,.C,p,q,by simp⟩
        exact ⟨.A,.C,.B,p,by grind,by simp⟩
      exact ⟨.B,.C,.A,by grind,by grind,by simp⟩
  obtain ⟨i,j,k,u,v,q⟩:=exist
  refine ⟨orderFour o i j k,⟨?_,?_⟩,l,u,v⟩
  · intro r s
    cases r <;> cases s <;> simp only [orderFour] <;> grind
  intro r
  by_cases h:r=o
  · exact ⟨.A,h.symm⟩
  by_cases m:r=i
  · exact ⟨.B,m.symm⟩
  by_cases n:r=j
  · exact ⟨.C,n.symm⟩
  exact ⟨.D,show k=r by grind [cases Role]⟩

end Census

end
end Aperture101.Motion

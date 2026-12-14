import ApertureShale101
import SwiftCenter101
/- Apply the rank center theorem at a generic edge, and bring its parameters back down to the boards. -/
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

def fixed (A:Ultra) (C:∀n,Stage V K R J D m o n) (M:Motor (Cloud A K))
    (a b c:Cloud A K):Prop:=
  basis A C a ∧ basis A C b ∧ basis A C c ∧ (∀i∈M.script8,basis A C i) ∧
  (a≠0∨b≠0∨c≠0) ∧
  ∀i,(b+c*(pts A C i).y)*((pts A C i).u-M.X (pts A C i).x (pts A C i).y)=
    (a+c*(pts A C i).x)*((pts A C i).v-M.Y (pts A C i).x (pts A C i).y)

theorem pin (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:(bed C).Thick A)
    (t:∀i j:Role,i≠j→Separate (basis A C) (pts A C i) (pts A C j)):
    ∃a b c:Cloud A K,∃M:Motor (Cloud A K),fixed A C M a b c:=by
  obtain ⟨p,h,l,u,v⟩:=sort (fun i=>High (basis A C) (pts A C i))
    (o:=o) (low law cg bar cp w) (three law cg bar cp w)
  have eq:∀i j:Role,i≠j→(pts A C i).x≠(pts A C j).x:=by
    intro i j d
    refine (diff_iff A (xx C i) (xx C j)).mpr (A.more w.rows ?_)
    intro n e
    let n₀:=(bed C).board n
    let e₀:=(bed C).row n
    change (C n₀).x (name i e₀) ≠ (C n₀).x (name j e₀)
    have g:=gap_apart (C n₀).raw.gp ((C n₀).sub.subset e) d
    change (C n₀).x (name i e₀)+1 ≤(C n₀).x (name j e₀) ∨
      (C n₀).x (name j e₀)+1 ≤(C n₀).x (name i e₀) at g
    grind
  let z (n:Nat):=(C ((bed C).board n)).w ((bed C).row n)
  have col:∀i:Role,(pts A C i).y=mk A (fun n=>(z n).1)*(pts A C i).x+mk A (fun n=>(z n).2):=by
    intro i
    refine (agree_iff A (yy C i) (fun n=>(z n).1*xx C i n+(z n).2)).mpr
      (A.more w.rows ?_)
    intro n e
    let B:=C ((bed C).board n)
    exact B.raw.sh _ (B.sub.subset e) _ (chosen i _)
  let D:=fun n=>(C n).d
  obtain ⟨a,b,c,M,r,s,q,f,ne,g⟩:=Array101.Swift.center ((characteristic K).cloud A)
    (ground A (bed C).board) (algebraic _ _) total (dial A (bed C).board D)
    (fun _ _=>trivial) (stable D) (fun j=>pts A C (p j))
    (fun _=>⟨trivial,trivial,rfl,rfl,rfl,rfl⟩)
    (fun i=>position law cg bar cp w (p i))
    (fun i j d=>t _ _ (h.1 i j d)) l u v (fun i j d=>eq _ _ (h.1 i j d))
    ⟨_,_,fun i=>col (p i)⟩
  refine ⟨a,b,c,M,r,s,q,f,ne,?_⟩
  intro i
  obtain ⟨j,rfl⟩:=h.2 i
  exact g j
def hull (A:Ultra) (τ:Nat→Nat) (M:Nat→Motor K):Motor (Cloud A K):=
  ⟨mk A (fun u=>(M (τ u)).p),
    mk A (fun u=>(M (τ u)).q),
    mk A (fun u=>(M (τ u)).a),
    mk A (fun u=>(M (τ u)).b),
    mk A (fun u=>(M (τ u)).c),
    mk A (fun u=>(M (τ u)).d),
    mk A (fun u=>(M (τ u)).i),
    mk A (fun u=>(M (τ u)).j)⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restore {τ:Nat→Nat} {M:Motor (Cloud A K)}
    (b:∀i∈M.script8,fiber A τ i):
    ∃N:Nat→Motor K,hull A τ N=M:=by
  cases M with
  | mk p q a b₀ c d i j=>
    simp only [Motor.script8,List.mem_cons,List.not_mem_nil,or_false] at b
    obtain ⟨p₁,p₂⟩:=b p (by simp)
    obtain ⟨q₁,q₂⟩:=b q (by simp)
    obtain ⟨a₁,a₂⟩:=b a (by simp)
    obtain ⟨b₁,b₂⟩:=b b₀ (by simp)
    obtain ⟨c₁,c₂⟩:=b c (by simp)
    obtain ⟨d₁,d₂⟩:=b d (by simp)
    obtain ⟨i₁,i₂⟩:=b i (by simp)
    obtain ⟨j₁,j₂⟩:=b j (by simp)
    refine ⟨fun n=>⟨p₁ n,q₁ n,a₁ n,b₁ n,c₁ n,d₁ n,i₁ n,j₁ n⟩,?_⟩
    rw [←p₂,←q₂,←a₂,←b₂,←c₂,←d₂,←i₂,←j₂]
    rfl

theorem four {F:Nat→Role→Prop} (p:∀i,A.p (fun n=>F n i)):
    A.p (fun n=>∀i,F n i):=by
  apply A.more (A.both (p .A) (A.both (p .B) (A.both (p .C) (p .D))))
  intro n u i
  cases i
  · exact u.1
  · exact u.2.1
  · exact u.2.2.1
  exact u.2.2.2

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem certify {a b c:Cloud A K} {M:Motor (Cloud A K)}
    (h:fixed A C M a b c):
    ∃a b c:Nat→K,∃M:Nat→Motor K,
      often A C (fun n e=>(a n≠0∨b n≠0∨c n≠0) ∧
        radialRow (M n) (C n).d (a n) (b n) (c n) (C n).x (C n).y e):=by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,p,ne,t⟩:=h
  obtain ⟨N,rfl⟩:=restore p
  let r:=(bed C).board
  have nz:A.p (fun n=>a (r n)≠0∨b (r n)≠0∨c (r n)≠0):=by
    rcases ne with ha|hb|hc
    · exact A.more ((diff_iff A _ (fun _=>0)).mp ha) (fun _ l=>Or.inl l)
    · exact A.more ((diff_iff A _ (fun _=>0)).mp hb) (fun _ l=>Or.inr (Or.inl l))
    exact A.more ((diff_iff A _ (fun _=>0)).mp hc) (fun _ l=>Or.inr (Or.inr l))
  refine ⟨a,b,c,N,A.both nz ?_⟩
  apply four
  intro i
  exact (agree_iff A
    (fun n=>(b (r n)+c (r n)*yy C i n)*(uu C i n-(N (r n)).X (xx C i n) (yy C i n)))
    (fun n=>(a (r n)+c (r n)*xx C i n)*(vv C i n-(N (r n)).Y (xx C i n) (yy C i n)))).mp (t i)

theorem block (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (C:∀n,Stage V K R J D m o n):False:=by
  obtain ⟨A,w,p⟩:=twins (bed C) (frames C)
  obtain ⟨_,_,_,_,t⟩:=pin law cg bar cp w p
  obtain ⟨a,b,c,M,h⟩:=certify t
  let P (n:Nat) (e:Quad V):=(a n≠0∨b n≠0∨c n≠0) ∧
    rayConflict (C n).d m o (C n).x (C n).y (C n).f (C n).g (M n) (a n) (b n) (c n) e
  have ev:often A C P:=A.more (A.both w.rows h)
    (fun _ d=>⟨d.2.1,(C _).cut _ d.1,d.2.2⟩)
  apply cannot w ev
  intro B bp
  obtain ⟨N,_,v⟩:=ray_route law cg bar cp R rp J B m bp o
  refine ⟨N,?_⟩
  intro n hn e _ g
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ z=>z.2)))
    (v hn (C n).raw (C n).strong total (fun _ _=>⟨trivial,trivial⟩) (C n).live
       (C n).ne _ _ (C n).act₁ (C n).act₂ (M n) _ _ _ g.1)

end Census

end
end Aperture101.Motion

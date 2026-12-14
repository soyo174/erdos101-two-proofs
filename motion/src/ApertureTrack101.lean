import ApertureRoll101
/- The entire local field of real resolved observables has finite rank, unchanged by all bounded rerootings. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {B D m k : Nat} {S : K→Prop}

variable {r : Nat→Sheet V K B D} {z f : Nat→Quad V}

def Close (A : Ultra) (r : Nat→Sheet V K B D) (z f : Nat→Quad V) :=
  ∃m,A.p (fun n=>Radar.dist (r n).s (r n).x (r n).y (r n).Z (z n) (f n) ≤ m)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Close.rev (p : Close A r z f) : Close A r f z := by
  obtain ⟨m,h⟩ := p
  refine ⟨m,A.more h ?_⟩
  intro n u
  have flip : Radar.meets (r n).x (r n).y (r n).Z (f n) (z n) =
      Radar.meets (r n).x (r n).y (r n).Z (z n) (f n) := by
    funext i
    unfold Radar.meets
    exact propext Or.comm
  unfold Radar.dist at *
  rw [flip]
  exact u

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reroot (l : Ready r) (a : Active A r z) (b : Active A r f)
    (p : Close A r z f) : Below (fieldOf A S r f) (fieldOf A S r z) := by
  obtain ⟨m,hm⟩ := p
  rintro w ⟨k,hk,v⟩
  let d := m+Horizon.roof B D*k+4
  have hd : 4≤d := by unfold d;omega
  refine ⟨d,hd,Scope.increase S (R:=fun n=>coords (r n) (f n) k) ?_ v⟩
  apply A.more (A.both hm (A.both (ongoing l b hk) (ongoing l a hd)))
  intro n e
  have c := (r n).all.nest (f n) k (z n) d e.2.1 e.2.2
    (Nat.le_trans (Nat.add_le_add_right e.1 _) (Nat.le_add_right _ 4))
  exact book_more c.1 c.2

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unchanged (l : Ready r) (a : Active A r z) (b : Active A r f)
    (p : Close A r z f) : visible A S r z=visible A S r f := by
  funext u
  apply propext
  constructor
  · rintro ⟨x,w,d⟩
    exact ⟨x,reroot l b a p.rev w,d⟩
  rintro ⟨x,w,d⟩
  exact ⟨x,reroot l a b p w,d⟩

theorem resolved (l : Ready r) (a : Active A r z) (g : Base S) :
    Controls S (visible A S r z) (8192*Horizon.limitSize B D) := by
  rw [show 8192*Horizon.limitSize B D=2*(4096*Horizon.limitSize B D) by omega]
  apply algebra (A:=A) g
  intro w hw
  obtain ⟨k,hk,m⟩ := common_pool l a hw
  refine moving (u:=fun n=>(r n).u (z n) k) (t':=fun n=>(r n).F (z n) k)
    (x:=fun n=>(r n).x) (y:=fun n=>(r n).y) (Z:=fun n=>(r n).Z)
    (m:=Horizon.limitSize B D*k) (z 0).a ?_ m
  apply A.more (ongoing l a hk)
  intro n h
  exact ⟨((r n).all.rich (z n) k h).1.2.2.1,photographed (r n).all h⟩

omit [Field E] in
theorem sequence (cp : Supremum K) (h : Net.Inputs V E K) :
    ∃D B:Nat,0<D ∧ 0<B ∧ ∃r:Nat→Sheet V K B D,Ready r := by
  obtain ⟨D,B,d,b,p⟩ := Horizon.from_inputs cp h
  have exists_at (n:Nat) : ∃s:Sheet V K B D,n+1≤s.s.length := by
    obtain ⟨s,t,W,x,y,Z,u,F,w,g⟩ := p (n+1)
    exact ⟨⟨s,t,W,x,y,Z,u,F,g⟩,w⟩
  exact ⟨D,B,d,b,Classical.axiomOfChoice exists_at⟩


end
end Aperture101.Germ

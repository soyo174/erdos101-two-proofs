import ApertureNavigator101
/- Every bounded-label-angle quotient at every named mark has its limit in one common residue field. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}


variable {S:K→Prop} {f:Nat→Quad V}

def tau (r:Sheet V K B D) := ratio Net.dots r.x

theorem ratio_visible (cp:Supremum K) (l: Ready R) (a:Active A R z)
    (b:Active A R f) (d:Close A R z f) :
    ∃v:K, visible A S R z v ∧ Follows A (fun n=>tau (R n) (f n)) v := by
  have get (q:Role) := angles (S:=S) cp l a b d (i:=fun n=>name q (f n))
    (A.all fun n=>chosen q _)
  obtain ⟨x,X,hx⟩ := get .A
  obtain ⟨y,Y,hy⟩ := get .B
  obtain ⟨w,W,hw⟩ := get .C
  have h := hy.sub hx
  have ne : y-x≠0 := by
    intro eq
    rw [eq] at h
    obtain ⟨q,u,v⟩ := scale_down (K:=K) (w:=2) (t:=1) (by grind) (by grind)
    obtain ⟨n,m,t⟩ := Ultra.exists_at (A.both b (h q u))
    have ge : (R n).x (f n).a + 1 ≤ (R n).x (f n).b :=
      ((R n).all.arena.gap _ ((R n).all.sub.subset m) _ ((R n).all.sub.subset m)).1
    change Box q ((R n).x (f n).b-(R n).x (f n).a-0) at t
    unfold Box at t
    grind
  have F := residue_field (S:=S) l a
  refine ⟨(w-x)*(y-x)⁻¹,F.mul (F.sub W X) (F.inv (F.sub Y X) ne),?_⟩
  simp only [tau,ratio,Field.div_eq_mul_inv]
  exact (hw.sub hx).prod (h.inv ne)

def Tracks (A:Ultra) (R:Nat→Sheet V K B D) (z:Nat→Quad V) (a:List Key→K) :=
  ∀w,Follows A (fun n=>tau (R n) (path R z w n)) (a w)

theorem Pass.track (h:Pass A R P T p z) (cp:Supremum K) (l:Ready R) :
    ∃a:List Key→K,Tracks A R z a ∧ ∀w,visible A S R z (a w) := by
  obtain ⟨a,g⟩ := Classical.axiomOfChoice
    (fun w=>ratio_visible (S:=S) cp l h.active (h.live w) (h.close w))
  exact ⟨a,fun w=>(g w).2,fun w=>(g w).1⟩


variable {a:List Key→K}

def echoes (a:List Key→K) (q:Role) (w:List Key) (k:Nat) :=
  part (List.range k) (fun i=>a w=a (trail w q i))

def frequent (a:List Key→K) (q:Role) (w:List Key) :=
  ∃Q m:Nat,∀k:Nat, m≤k→k≤Q*(echoes a q w k).length

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scarce {q:Role} {w:List Key} (h:¬frequent a q w) (Q m:Nat) :
    ∃k:Nat,m≤k ∧ Q*(echoes a q w k).length<k := by
  apply Classical.byContradiction
  intro t
  exact h ⟨Q,m,fun k l=>Nat.le_of_not_gt fun b=>t ⟨k,l,b⟩⟩

theorem Tracks.repeated {ε:K} {w u:List Key} (h:Tracks A R z a) (d:a w=a u)
    (pos:0<ε) :
    A.p (fun n=>Box ε (tau (R n) (path R z w n) - tau (R n) (path R z u n))) := by
  have b := (h w).sub (h u)
  rw [d,show a u-a u=0 by grind] at b
  apply A.more (b ε pos)
  intro n k
  unfold Box at k ⊢;grind

end
end Aperture101.Meridian

import ApertureScreen101
/- Sparse relations against the near labels in any role, including a second copy of the same role. -/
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
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

open Array101.Abel.Palette


def joinList (s:List V) (L:V→List V) := s.flatMap fun i=>(L i).map (fun j=>(i,j))

theorem joined {s:List V} {L:V→List V} {i j:V} (u:i∈s) (v:j∈L i) :
    (i,j)∈joinList s L := List.mem_flatMap.mpr ⟨i,u,List.mem_map_of_mem v⟩

theorem join_budget (s:List V) (L:V→List V) (h:∀i,k*(L i).length≤n) :
    k*(joinList s L).length≤s.length*n := by
  induction s with
  | nil=>simp [joinList]
  | cons i s ih=>
    rw [List.length_cons,Nat.succ_mul]
    have t:=Nat.add_le_add (h i) ih
    simp only [joinList,List.flatMap_cons,List.length_append,List.length_map,Nat.mul_add] at *
    omega

def labels (z:Nat→Quad V) (q:Role) : RayID V := fun n=>name q (z n)
def panel (R:Nat→Sheet V K B D) := fun n=>(R n).s
def scanCost (B D N M Q:Nat) := 4*D*(Q*Burst.cap B (8*D) N M)

def blur (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (q:Role) (N M:Nat)
    (H:Scan V) (z:Nat→Quad V) :=
  ∃(j:RayID V) (v:Nat→Quad V),
    A.p (fun n=>v n∈(R n).t ∧ attends (v n) (j n) ∧
      1≤(N:K)*Net.rad ((R n).x (j n)-(R n).x (name q (z n))) ∧
      Radar.dist (R n).s (R n).x (R n).y (R n).Z (z n) (v n)≤M) ∧
    parallelHit A H (labels z q) j ∧
    ¬sightings base A H (panel R) j

variable {N J Q:Nat}
theorem blur_fence (base:V) (A:Ultra) (R:Nat→Sheet V K B D) (q:Role)
    (hN:0<N) (M:Nat) (H:Scan V) (hd:0<D) : Fence A R (blur base A R q N M H) := by
  intro Q _
  obtain ⟨L,b,s⟩:=unseen base A H (panel R) (scanCost B D N M Q)
  refine ⟨fun n=> Burst.Hit (R n).s (R n).t (R n).x (R n).y (R n).Z (8*D) N M
      (joinList (R n).s (L n)),A.more b ?_,?_⟩
  · intro n h
    have a:=(R n).all
    let bad:=joinList (R n).s (L n)
    have c:=a.arena.hits hN M bad
    have e:= (a.sub.filter (p:=fun e=>decide (Burst.Hit (R n).s (R n).t
      (R n).x (R n).y (R n).Z (8*D) N M bad e))).length_le
    have t:=Nat.le_trans (join_budget (R n).s _ h) a.dense
    rw [scanCost,Nat.mul_assoc (4*D)] at t
    have u:= Nat.le_of_mul_le_mul_left t (Nat.mul_pos (by decide:0<4) hd)
    refine Nat.le_trans (Nat.mul_le_mul_left Q (Nat.le_trans e c)) ?_
    rw [Nat.mul_left_comm Q, Nat.mul_comm]
    exact u
  intro z active p
  obtain ⟨j,v,e,u,f⟩:=p
  have r:=s _ j (A.more e fun n q=>incident_mem (R n).all.arena.graph q.1 q.2.1) u f
  apply A.more (A.both active (A.both e r))
  rintro n ⟨am,⟨c,y,g,t⟩,b⟩
  have a:=(R n).all
  have i:=incident_mem a.arena.graph (a.sub.subset am) (chosen q _)
  exact ⟨(_,j n),joined i b,a.clean _ am,chosen _ _,g,_,c,y,t⟩

def bearing (R:Nat→Sheet V K B D) (z:Nat→Quad V) (q:Role) :=
  fun n=>(R n).x (name q (z n))

def touched (A:Ultra) (R:Nat→Sheet V K B D) (z:Nat→Quad V) :=
  A.p fun n=>z n∈(R n).t

theorem distinct_gap (cp:Supremum K) (m:Follows A X x) (n:Follows A Y y) (d:x≠y) :
    ∃N:Nat,0<N ∧ A.p (fun a=>1≤(N:K)*Net.rad (Y a-X a)) := by
  obtain ⟨t,p,w⟩:=high_enough (n.sub m) (by grind)
  obtain ⟨N,v⟩:=Sundial.arch cp t⁻¹
  have g:=invpositive p
  have b:0<(N:K):=by grind
  have hn:0<N:=by
    by_cases h:N=0
    · rw [h] at b;grind
    omega
  have a:=OrderedRing.mul_lt_mul_of_pos_right v p
  have c:=Field.inv_mul_cancel (show t≠0 by grind)
  refine ⟨N,hn,A.more w ?_⟩
  intro i j
  have := OrderedRing.mul_le_mul_of_nonneg_left j.2 (Std.le_of_lt b)
  grind

theorem sights {base:V} {H:Scan V}
    (c:∀N M,0<N→¬blur base A R q N M H z) (cp:Supremum K)
    (f:touched A R z') (p:Germ.Close A R z z')
    (u:Follows A (bearing R z q) x) (v:Follows A (bearing R z' l') y) (d:x≠y)
    (b:parallelHit A H (labels z q) (labels z' l')) :
    sightings base A H (panel R) (labels z' l') := by
  obtain ⟨N,hN,w⟩:=distinct_gap cp u v d
  obtain ⟨M,h⟩:=p
  apply Classical.byContradiction
  intro miss
  apply c N M hN
  refine ⟨_,z',A.more (A.both f (A.both w h)) ?_,b,miss⟩
  intro n i
  exact ⟨i.1,chosen _ _,i.2⟩

end
end Aperture101.Meridian

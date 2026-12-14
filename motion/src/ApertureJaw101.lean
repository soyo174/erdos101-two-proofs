import ApertureTwice101
/- Fixed incidence lists by renaming, with capacities and all genuine velocities preserved. -/
namespace Array101.OrderCut
export Array101.Sail (pick)
end Array101.OrderCut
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

theorem rename_pick (f:V→I) (e:Quad V) (k:Nat) (i:Role) :
    pick k i (rowMap f e)=f (pick k i e):=by
  unfold pick
  cases spinRole k i <;> rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem restore {p:V→I} {q:I→V} (b:Back s p q)
    (r:FrameGraph s t (point g h))
    (u:Movable k (t.map (rowMap p)) (g∘q) (w'∘rowMap q)) : Movable k t g w' := by
  obtain ⟨M,f⟩:=u
  refine ⟨M∘p,?_⟩
  intro e he
  obtain ⟨m,a,z⟩:=f _ (List.mem_map_of_mem he)
  refine ⟨m,a,?_⟩
  intro i hi
  have a:=z i hi
  simp only [Function.comp_apply,rename_pick,rowBack b r he,
    b _ (incident_mem r he (chosen _ e))] at a
  exact a

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem freeze_kit {p:V→I} {q:I→V}
    (b:Back s p q) {L:List (K×K)} {F:List (K×K)→List K}
    (r:kit k m D R g h w' s t L F) :
    OnRoll k (t.map (rowMap p)) (g∘q) (h∘q) (w'∘rowMap q) ∧ L.length≤D*m ∧
    ∀e∈t.map (rowMap p),sky (g∘q) (h∘q) (pick k .D e)∈L ∧ spare k (g∘q) (F L) e:=by
  obtain ⟨r,_,_,l,m⟩:=r
  have eq (e) (he:e∈t) (i:Role):q (p (pick k i e))=pick k i e :=
    b _ (incident_mem r.gr he (chosen _ e))
  refine ⟨?_,l,?_⟩
  · intro u hu i
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hu
    simp only [rename_pick,Function.comp_apply,rowBack b r.gr he,eq _ he]
    exact r.sh _ he _ (chosen _ e)
  intro u hu
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hu
  simp only [sky,spare,Function.comp_apply,rename_pick,eq _ he]
  exact m e he

theorem movable_selection (cp:Supremum K) (m D k:Nat) (R:K)
    (P:Snapshot V K→Prop)
    (h:∀n:Nat,∃v:Snapshot V K,∃L:List (K×K),
      kit k m D R v.x v.y v.z v.s v.t L (coffer cp n) ∧ P v) :
    ∃v:Snapshot V K,P v ∧ Raw v.s v.t v.x v.y v.z R ∧ m*m≤D*v.t.length ∧
      v.s.length≤D*m ∧ Movable k v.t v.x v.z := by
  obtain ⟨v,r⟩:=axiomOfChoice h
  obtain ⟨L,o⟩:=axiomOfChoice r
  let T:=fun n=>(v n).t.map (rowMap (no (v n).s))
  have p:=fun n=>(o n).1.1.gr
  have z:=fun n=>(freeze (p n) (o n).1.2.2.1).2
  obtain ⟨E,_,B⟩:=free.some (tuples (palette (List.range (D*m))) (D*m*(D*m)))
    (fun n l=>T n=l) (free.all (fun n=>⟨_,z n,rfl⟩))
  by_cases g:Nonempty V
  case neg => exact ⟨v 0,(o 0).2,(o 0).1.1,(o 0).1.2.1,(o 0).1.2.2.1,
      fun _=>⟨0,0,0,0⟩,fun e _=>(g ⟨e.a⟩).elim⟩
  let base:=Classical.choice g
  let q:=fun n=>readAt base (v n).s
  let X:=fun n=>(v n).x∘q n
  let Y:=fun n=>(v n).y∘q n
  let W:=fun n=>(v n).z∘rowMap (q n)
  have j:=from_roll (characteristic K) cp (A:=free) (L:=L) (m:=D*m)
    (X:=X) (Y:=Y) (Z:=W) (k:=k) (t:=E)
    (free.more B (fun n hn=>by rw [←hn];exact freeze_kit (Germ.back _ _) (o n).1))
  obtain ⟨n,l,m'⟩:=Ultra.exists_at (free.both B j)
  rw [←l] at m'
  exact ⟨v n,(o n).2,(o n).1.1,(o n).1.2.1,(o n).1.2.2.1,restore
    (Germ.back base _) (p n) m'⟩

def Supply (V:Type) (R δ:K) (k J:Nat) :=
  ∀N l:Nat,∃v:Snapshot V K, Raw v.s v.t v.x v.y v.z R ∧
      N≤v.s.length ∧ v.s.length^2≤J*v.t.length ∧ Movable k v.t v.x v.z ∧
      ∀e∈v.t,Box (tiny K l) (v.x (pick k .D e)-δ)

private theorem scale {D N v e:Nat} (dp:0<D)
    (a:D*(N+1)*(D*(N+1))≤D*e) (b:v≤D*(D*(N+1))) (f:e≤v^2) :
    N≤v ∧ v^2≤D^3*e := by
  constructor
  · have m:=Nat.le_of_mul_le_mul_left (show D*((N+1)*(D*(N+1)))≤D*e from
      by rwa [←Nat.mul_assoc]) dp
    have j:N+1≤D*(N+1):=by simpa using Nat.mul_le_mul_right (N+1) dp
    have p:=Nat.le_trans (Nat.mul_le_mul_left (N+1) j) (Nat.le_trans m f)
    rw [Nat.pow_two] at p
    exact Nat.le_of_not_lt fun t=>Nat.not_lt_of_ge p (Nat.mul_lt_mul_of_lt_of_lt
      (by omega) (by omega))
  rw [Nat.pow_two]
  refine Nat.le_trans (Nat.mul_le_mul b b) ?_
  have t:=Nat.mul_le_mul_left (D*D) a
  rw [show D^3*e=D*D*(D*e) by grind,show D*(D*(N+1))*(D*(D*(N+1)))=
    D*D*(D*(N+1)*(D*(N+1))) by grind]
  exact t

theorem supply (cp:Supremum K) (dp:0<D) (src:Rescue V R k D H)
    (g:inclined V k H δ) : Supply V R δ k (D^3) := by
  intro N l
  obtain ⟨n,j⟩:=tiny_after cp (tiny_pos K l)
  let m:=D*(N+1)
  let P:=fun v:Snapshot V K=>∀e∈v.t,Box (tiny K l) (v.x (pick k .D e)-δ)
  have z (q:Nat):∃v:Snapshot V K,∃L,kit k m D R v.x v.y v.z v.s v.t L (coffer cp q) ∧ P v:=by
    obtain ⟨s,t,x,y,w,L,i,δ',ni,r,a⟩:=src m (total (cache cp q)) (Nat.mul_pos dp (by omega))
      (coffer cp q) (fun L _=>coffer_size cp q L) _ OrderedRing.zero_lt_one n
    exact ⟨⟨s,t,x,y,w⟩,L,r,fun e h=>(g _ _ _ _ (a e h).2).widen (Std.le_of_lt (j _ ni))⟩
  obtain ⟨v,u,r,a,b,p⟩:=movable_selection cp m D k R P z
  obtain ⟨v₀,v₁⟩:=scale dp a b (Array101.Hol.Physical.sides r.gr).2.2
  exact ⟨v,r,v₀,v₁,p,u⟩

end
end Aperture101.Motion

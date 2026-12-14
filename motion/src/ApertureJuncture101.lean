import ApertureThread101
/- Two constrained angular coordinates are incompatible with an independent opposite pair at algebraic cross-ratio. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}

variable {l r:List K} {U:K→Prop} {i j' k' l':Role} {v:Role→K} {u w:K}

theorem arity (h:Free S l) (b:Base S) (t:Base U)
    (bound:FiniteOver (Gen S r) U) (m:∀y∈l,U y) : l.length≤r.length := by
  induction h generalizing r with
  | nil=>simp
  | @cons S x l e _ ih=>
    obtain ⟨r',a,k⟩:=Drift.replace b t (Gen.sub S [x]) bound
      (Gen.has S (by simp:x∈[x])) (m x (by simp)) e
    have j:=ih (Gen.base _ _) k (fun _ y=>m _ (List.mem_cons_of_mem _ y))
    rw [List.length_cons];omega

theorem squeeze (h:Free S l) (b:Base S) (e:∀y∈l,Dep (Gen S r) y) :
    l.length≤r.length :=
  arity h b (Gen.base _ _) (finite_gen (Gen.base _ _) e) (fun _ a=>Gen.has _ a)

theorem fourth (i j k:Role) : ∃q:Role,i≠q ∧ j≠q ∧ k≠q := by
  apply Classical.byContradiction
  intro no
  have covers:[Role.A,Role.B,Role.C,Role.D]⊆[i,j,k]:=by
    intro y _
    have d:¬(i≠y ∧ j≠y ∧ k≠y):=fun p=>no ⟨y,p⟩
    simp;grind
  have h:[Role.A,Role.B,Role.C,Role.D].Nodup:=by simp
  have:=h.length_le_of_subset covers
  simp at this

def FlatPoint (S:K→Prop) (u w:K) (v:Role→K) (i:Role) :=
  ¬Free S [v i,u*v i+w]

def Diverse (S:K→Prop) (u w:K) (v:Role→K) :=
  ∀i j:Role,i≠j→Free S [v i,u*v i+w]→Free S [v j,u*v j+w]→
    Free S [v i,u*v i+w,v j,u*v j+w]

theorem third_free (b:Base S) (h:Triples S v)
    (a:Dep (Gen S [u,w]) (v i)) (d:Dep (Gen S [u,w]) (v j'))
    (ij:i≠j') (ik:i≠k') (jk:j'≠k') : ¬Dep (Gen S [u,w]) (v k') := by
  intro p
  have n:=squeeze (h _ _ _ ij ik jk) b (r:=[u,w]) (fun y e=>by simp at e;grind)
  simp at n

theorem cross_fiber (b:Base S) (h:CrossValue (v .A) (v .B) (v .C) (v .D) t) (ct:S t)
    (a:Dep (Gen S [u,w]) (v i)) (d:Dep (Gen S [u,w]) (v j'))
    (ij:i≠j') (ik:i≠k') (jk:j'≠k') (l':Role) :
    ¬Free S [v k',u*v k'+w,v l',u*v l'+w] := by
  intro free
  let p:=[u,w,v k']
  let T:=Gen S p
  let U:=Gen T [v i,v j']
  have o:=Gen.base S p
  have m:Below (Gen S [u,w]) T:=Gen.down (Below.self _) (by simp [p])
  have f:FiniteOver T U:=finite_gen o (fun x g=>by
    have r:=a.lift m;have s:=d.lift m
    simp at g;grind)
  have e:=Gen.base T [v i,v j']
  have z:Below T U:=Gen.sub T _
  have all:∀q,U (v q):=complete_three h e (z (Gen.sub S _ ct)) ij ik jk
    (Gen.has _ (by simp)) (Gen.has _ (by simp)) (z (Gen.has _ (by simp [p])))
  have line (q:Role):U (u*v q+w):=e.add (e.mul (z (Gen.has _ (by simp [p]))) (all q))
    (z (Gen.has _ (by simp [p])))
  have n:=arity free b e f (fun x g=>by
    simp at g
    rcases g with rfl|rfl|rfl|rfl <;> first |exact all _ |exact line _)
  simp [p] at n

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem diverse_four (cp:Supremum K) (b:Base S) (cl:∀a,Dep S a→S a)
    (h:CrossValue (v .A) (v .B) (v .C) (v .D) t) (ct:S t)
    (r:Triples S v) (f:Diverse S u w v)
    (ij:i≠j') (m:FlatPoint S u w v i) (n:FlatPoint S u w v j') : S u ∧ S w := by
  apply Classical.byContradiction
  intro no
  have a:=meets_curve cp b cl no m
  have d:=meets_curve cp b cl no n
  have full (q:Role) (e:i≠q) (g:j'≠q):Free S [v q,u*v q+w]:=
    Classical.byContradiction fun k=>third_free b r a d ij e g (meets_curve cp b cl no k)
  obtain ⟨k,o,p,_⟩:=fourth i j' j'
  obtain ⟨l,s,t,y⟩:=fourth i j' k
  exact cross_fiber b h ct a d ij o p l (f _ _ y (full k o p) (full l s t))

theorem masked_four (cp:Supremum K) (b:Base S) (cl:∀a,Dep S a→S a)
    (r:escape S v) (p:Pairs S v) (m:∀q,FlatPoint S u w v q) : S u ∧ S w := by
  apply Classical.byContradiction
  intro no
  let L:=[v .A,v .B,v .C,v .D]
  have all:∀x∈L,Dep (Gen S [u,w]) x:=by
    intro x e
    simp [L] at e
    rcases e with rfl|rfl|rfl|rfl <;> exact meets_curve cp b cl no (m _)
  exact r.above b (Gen.base _ _) p (finite_gen (Gen.base _ _) all) (fun i=>Gen.has _ (by
    cases i <;> simp [L]))
end
end Aperture101.Sundial

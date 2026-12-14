import RailWedge101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge box cleanBox cntSplit selected box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {P F : List (K×K)} {E T : List (Edge K)}
  {e f g i : Edge K} {v w : K×K} {u s t : K} {a : Bool}

theorem occupy {I J : Type} {l : List I} {m : List J} (R : I → J → Prop) (nd : l.Nodup)
    (ok : ∀i∈l, ∃j∈m,R i j)
    (single : ∀i∈l,∀i'∈l,∀j∈m,R i j → R i' j → i=i') :
    l.length≤m.length := by
  by_cases h : l=[]
  · simp [h]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l h
  obtain ⟨j,_,_⟩ := ok _ hi
  let f := fun i => if b:i∈l then choose (ok i b) else j
  have spec (i : I) (a : i∈l) : f i∈m ∧ R i (f i) := by
    rw [show f i = choose (ok i a) by simp [f,a]]
    exact choose_spec (ok i a)
  refine charge (f:=f) nd (fun _ a => (spec _ a).1) ?_
  intro i hi i' hh e
  exact single i hi i' hh _ (spec _ hi).1 (spec _ hi).2 (by rw [e];exact (spec _ hh).2)

def fork (E : List (Edge K)) (e:Edge K) := ∃f∈E, lifts e f

theorem planar (nd : E.Nodup) (val : ∀g∈E, Valid P g)
    (no : Quiet E) : E.length≤3*P.length := by
  have main : count E (fork E) ≤ (box P [true,false]).length := by
    refine occupy (fun e (z : (K×K)×Bool) => ∃f,Stop P E e f z.1 z.2) (nd.filter _) ?_ ?_
    · intro e he
      obtain ⟨m,h⟩ := select_in he
      obtain ⟨f,v,a,ok⟩ := exists_stop val m h
      exact ⟨(v,a),mem_box.mpr ⟨ok.atV,by cases a <;> simp⟩,f,ok⟩
    rintro _ _ _ _ _ _ ⟨_,j⟩ ⟨_,k⟩
    exact j.unique k val no
  have rest : count E (fun e => ¬fork E e)≤P.length := by
    refine charge (f:=Edge.l) (nd.filter _) (fun _ h => (val _ (select_in h).1).left) ?_
    intro e he f hf l
    obtain ⟨eu,en⟩ := select_in he
    obtain ⟨fu,fn⟩ := select_in hf
    have q : ¬f.L.1<e.L.1 := fun h => en ⟨f,fu,l,h⟩
    have p : ¬e.L.1<f.L.1 := fun h => fn ⟨e,eu,l.symm,h⟩
    have a := (val _ eu).start
    have b := (val _ fu).start
    rw [l] at a
    unfold Edge.atX ht at a b
    rw [show e.L.1=f.L.1 by grind] at a
    exact (val _ eu).unique (val _ fu) (Prod.ext (by grind) (by grind)) l
  rw [box_length] at main
  rw [←cntSplit E (fork E)]
  change count E (fork E)≤P.length*2 at main
  omega

def clashes (E : List (Edge K)) := Hol.select (box E E) (fun z => Cross z.1 z.2)

theorem linear (nd : E.Nodup) (val : ∀g∈E, Valid P g) :
    E.length≤3*P.length+(clashes E).length := by
  let p := fun e => ∃f∈E,Cross e f
  have m : count E p≤(clashes E).length := by
    apply occupy (fun e z => z.1=e) (nd.filter _)
    · intro e he
      obtain ⟨h,f,n,y⟩ := select_in he
      exact ⟨(e,f),selected.mpr ⟨mem_box.mpr ⟨h,n⟩,y⟩,rfl⟩
    exact fun _ _ _ _ _ _ i j => i.symm.trans j
  have u : count E (fun e => ¬p e) ≤ 3*P.length := by
    apply planar (nd.filter _) (fun e h => val e (select_in h).1)
    exact fun e h f g x => (select_in h).2 ⟨f,(select_in g).1,x⟩
  rw [←cntSplit E p]
  omega

omit [OrderedRing K] in
theorem double (p : Valid P e) (q : Valid P f) (b : Valid P g) (c : Valid P i)
    (w : Cross e f) (h : Cross g i) (q1 : e.L=g.L) (q2 : f.L=i.L) :
    e=g ∧ f=i := by
  obtain ⟨n,x,x1,x2,x3,x4,t⟩ := w
  obtain ⟨_,y,y1,y2,y3,y4,r⟩ := h
  have a : e.atX y=f.atX y := by
    unfold Edge.atX at *
    rw [q1,q2]; exact r
  have eq : x=y := Classical.byContradiction (fun ne => n (coincide t a ne))
  subst y
  exact ⟨p.equal b q1 _ x1 (by grind) y1 (by grind),
    q.equal c q2 _ x3 (by grind) y3 (by grind)⟩

omit [OrderedRing K] in
theorem exposure (nd:E.Nodup) (val : ∀e∈E, Valid P e) (bel : ∀e∈E,e.L∈F) :
    (clashes E).length≤F.length*F.length := by
  rw [←box_length]
  refine charge (f:=fun z => (z.1.L,z.2.L)) ((cleanBox nd nd).filter _) ?_ ?_
  · intro z hz
    obtain ⟨a,b⟩ := mem_box.mp (select_in hz).1
    exact mem_box.mpr ⟨bel _ a,bel _ b⟩
  intro z hz w hw eq
  obtain ⟨a,b⟩ := mem_box.mp (select_in hz).1
  obtain ⟨u,v⟩ := mem_box.mp (select_in hw).1
  obtain ⟨a',b'⟩ := Prod.mk.inj eq
  obtain ⟨k,l⟩ := double (val _ a) (val _ b) (val _ u) (val _ v)
     (select_in hz).2 (select_in hw).2 a' b'
  exact Prod.ext k l

end
end Array101.Rail
#print axioms Array101.Rail.linear
#print axioms Array101.Rail.exposure
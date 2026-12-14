import RailCross101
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

def passes (p f : K×K) := ht f p.1=p.2
def visits (F : List (K×K)) (p : K×K) := count F (passes p)
def spans (P F : List (K×K)) :=
  Hol.select (Abel.tidy ((box F (box P P)).map fun z => Edge.mk z.2.1 z.2.2 z.1)) (Valid P)
def inc (P F : List (K×K)) :=
  Hol.select (box P F) (fun z => passes z.1 z.2)
def forward (P : List (K×K)) (p : K×K) (f : K×K) :=
  ∃q∈P, p.1<q.1 ∧ passes q f

omit [OrderedRing K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem at_all (P F : List (K×K)) : total P (visits F)=(inc P F).length :=
  Abel.table P F passes

omit [OrderedRing K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem spans_in (h : e ∈ spans P F) : Valid P e ∧ e.L∈F := by
  obtain ⟨m,a⟩ := select_in h
  obtain ⟨z,q,rfl⟩ := List.mem_map.mp (Abel.mem_tidy.mp m)
  exact ⟨a,(mem_box.mp q).1⟩

theorem costs (np : P.Nodup) (nf : F.Nodup) :
    total P (visits F)≤(spans P F).length+F.length := by
  let j := fun z:(K×K)×(K×K) => forward P z.1 z.2
  have nd : (inc P F).Nodup := (cleanBox np nf).filter _
  rw [at_all,←cntSplit _ j]
  apply Nat.add_le_add
  · refine occupy (fun z e => e.l=z.1 ∧ e.L=z.2) (nd.filter _) ?_ ?_
    · intro z hz
      obtain ⟨m,b⟩ := select_in hz
      obtain ⟨m,a⟩ := select_in m
      obtain ⟨zp,zf⟩ := mem_box.mp m
      obtain ⟨q,hq,⟨lt,r⟩,y⟩ := Ordered.least (l:=P)
        (fun q => z.1.1<q.1 ∧ passes q z.2) Prod.fst b
      let e := Edge.mk z.1 q z.2
      have v : Valid P e := by
        refine ⟨zp,hq,lt,a,r,?_⟩
        intro w hw h i k
        exact (Std.not_le.mpr i) (y w hw ⟨h,k⟩)
      refine ⟨e,selected.mpr ⟨Abel.mem_tidy.mpr ?_,v⟩,rfl,rfl⟩
      exact List.mem_map.mpr ⟨(z.2,z.1,q),mem_box.mpr ⟨zf,mem_box.mpr ⟨zp,hq⟩⟩,rfl⟩
    exact fun _ _ _ _ _ _ h i => Prod.ext (h.1.symm.trans i.1) (h.2.symm.trans i.2)
  refine charge (f:=Prod.snd) (nd.filter _)
    (fun _ h => (mem_box.mp (select_in (select_in h).1).1).2) ?_
  intro z hz m hm f
  obtain ⟨h,hn⟩ := select_in hz
  obtain ⟨i,hi⟩ := select_in hm
  obtain ⟨h,a⟩ := select_in h
  obtain ⟨i,b⟩ := select_in i
  have v : ¬z.1.1<m.1.1 := fun u => hn ⟨_,(mem_box.mp i).1,u,by rw [f];exact b⟩
  have w : ¬m.1.1<z.1.1 := fun u => hi ⟨_,(mem_box.mp h).1,u,by rw [←f];exact a⟩
  refine Prod.ext (Prod.ext (by grind) ?_) f
  unfold passes at a b
  grind

theorem incidence (np:P.Nodup) (nf:F.Nodup) {b:Nat} (h:0<b) :
    b^2*total P (visits F) ≤ b^2*F.length+3*b^3*P.length+F.length^2 := by
  let E:=spans P F
  have nd:E.Nodup:=(Abel.clean _).filter _
  have val (e) (h:e∈E):Valid P e:=(spans_in h).1
  have q := exposure (F:=F) nd val (fun _ m => (spans_in m).2)
  have w := crossing np nd val (b-1)
  rw [Nat.sub_add_cancel h] at w
  have v := Nat.mul_le_mul_left (b^2) (costs np nf)
  rw [Nat.mul_add] at v
  rw [Nat.pow_two F.length]
  unfold E at *
  omega

theorem rich (np:P.Nodup) (nf:F.Nodup) {b:Nat} (h:0<b)
    (high : ∀p∈P,6*b≤visits F p) :
    3*b^3*P.length≤b^2*F.length+F.length^2 := by
  have c : total P (fun _ => 6*b)≤total P (visits F) := total_mono _ high
  rw [total_flat] at c
  have i := Nat.le_trans (Nat.mul_le_mul_left _ c) (incidence np nf h)
  rw [show b^2*(P.length*(6*b))=2*(3*b^3*P.length) by grind] at i
  omega

end
end Array101.Rail
#print axioms Array101.Rail.incidence
#print axioms Array101.Rail.rich
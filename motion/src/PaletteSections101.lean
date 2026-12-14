import PaletteShrink101
import WaveSeed101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101 OrderCut Wave Aperture101.Meridian
open Array101.Hol.Physical (sides)
variable {S F U B : List (Quad V)}

abbrev Piece (V:Type) := List V × List (Quad V)
variable {L : List (Piece V)}

structure Partition (s:List V) (t:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (R:K) (H k:Nat) (L:List (Piece V)) : Prop where
  labels : (L.flatMap Prod.fst).Nodup
  marks : (L.flatMap Prod.snd).Nodup
  guests : ∀p∈L,p.1.Sublist s ∧ p.2.Sublist t
  clean : ∀p∈L,Raw p.1 p.2 x y Z R ∧ Strong p.1 p.2 H
  active : ∀p∈L,k<p.1.length ∧ ∀i∈p.1,Used p.2 i
  cost : 2*H*t.length ≤
    2*H*(L.flatMap Prod.snd).length + s.length*s.length + 2*H*k*s.length

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Partition.cap (p:Partition s t x y Z R H k L) :
    L.length*(k+1) ≤ (L.flatMap Prod.fst).length ∧
      (L.flatMap Prod.fst).length ≤ s.length ∧
      (L.flatMap Prod.snd).length ≤ t.length := by
  refine ⟨?_,p.labels.length_le_of_subset ?_,p.marks.length_le_of_subset ?_⟩
  · suffices aux : ∀L:List (Piece V),(∀q∈L,k<q.1.length) →
        L.length*(k+1)≤(L.flatMap Prod.fst).length from aux L (fun _ m=>(p.active _ m).1)
    intro F
    induction F with
    | nil=>simp
    | cons i l ih=>
      intro test
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm _ (k+1)]
      exact Nat.add_le_add (test i (by simp)) (ih (fun _ h=>test _ (List.mem_cons.mpr (.inr h))))
  · intro i m
    obtain ⟨q,g,v⟩ := List.mem_flatMap.mp m
    exact (p.guests _ g).1.subset v
  intro i m
  obtain ⟨q,g,v⟩ := List.mem_flatMap.mp m
  exact (p.guests _ g).2.subset v

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem used_of_strong (q:Raw s t x y Z R) (b:Strong s t H) (n:2≤s.length)
    (v:i∈s) : Used t i := by
  have a := b (·=i)
  have d := Abel.cntSplit s (·=i)
  rw [singlemem q.gr.nv v,Nat.one_mul] at a
  rw [singlemem q.gr.nv v] at d
  have nn : 0<(Hol.select t (link (·=i))).length :=
    Nat.pos_of_mul_pos_left (show 0<H*Hol.count t (link (·=i)) by omega)
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nn)
  obtain ⟨p,j,_,u,_⟩ := Hol.select_in m
  exact ⟨_,p,u ▸ chosen j e⟩

private theorem settle {i j u v w b d : Nat}
    (split : b+d=n) (h : m ≤ i+j+w) (fee : H*w < b*d)
    (p : 2*H*i ≤ 2*H*u+b*b+2*H*k*b)
    (q : 2*H*j ≤ 2*H*v+d*d+2*H*k*d) :
    2*H*m ≤ 2*H*(u+v)+n*n+2*H*k*n := by
  subst n
  have h' := Nat.mul_le_mul_left (2*H) h
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem both {G : List (Piece V)} (P:V→Prop)
    (fee:H*Hol.count t (link P)<Hol.count s P*Hol.count s (fun i=>¬P i))
    (p : Partition (Hol.select s P) (Hol.select t (Wave.full P)) x y Z R H k L)
    (q : Partition (Hol.select s (fun i=>¬P i)) (Hol.select t (Wave.full (fun i=>¬P i)))
      x y Z R H k G) :
    Partition s t x y Z R H k (L++G) := by
  constructor
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨p.labels,q.labels,?_⟩
    intro a ha b hb eq
    obtain ⟨i,r,d⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,u,v⟩ := List.mem_flatMap.mp hb
    have lp := (Hol.select_in ((p.guests _ r).1.subset d)).2
    have lq := (Hol.select_in ((q.guests _ u).1.subset v)).2
    exact lq (eq ▸ lp)
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨p.marks,q.marks,?_⟩
    intro a ha b hb eq
    obtain ⟨i,r,d⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,u,v⟩ := List.mem_flatMap.mp hb
    have lp := (Hol.select_in ((p.guests _ r).2.subset d)).2 .A
    have lq := (Hol.select_in ((q.guests _ u).2.subset v)).2 .A
    exact lq (eq ▸ lp)
  · intro f u
    rcases List.mem_append.mp u with m|m
    · exact ⟨(p.guests _ m).1.trans List.filter_sublist,(p.guests _ m).2.trans List.filter_sublist⟩
    · exact ⟨(q.guests _ m).1.trans List.filter_sublist,(q.guests _ m).2.trans List.filter_sublist⟩
  · exact fun f u=>(List.mem_append.mp u).elim (p.clean f) (q.clean f)
  · exact fun f u=>(List.mem_append.mp u).elim (p.active f) (q.active f)
  rw [List.flatMap_append,List.length_append]
  refine settle (Abel.cntSplit s P) (sumParts _ (Wave.full P) (Wave.full (fun i=>¬P i))
    (link P) ?_) fee p.cost q.cost
  intro e _
  by_cases m:Wave.full P e
  · exact .inl m
  by_cases n:Wave.full (fun i=>¬P i) e
  · exact .inr (.inl n)
  obtain ⟨i,h⟩ := Classical.not_forall.mp m
  obtain ⟨j,g⟩ := Classical.not_forall.mp n
  exact .inr (.inr ⟨j,i,Classical.byContradiction g,h⟩)

/- Split all labels only as needed to make every retained piece strong.
Every split is charged to its own separated label pairs, even in an
arbitrary real subchart. There is no loss factor per retained piece. -/
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sections {s:List V} {t:List (Quad V)} (q:Raw s t x y Z R) (H:Nat) (k:Nat) (pk:0<k) :
    ∃L:List (Piece V), Partition s t x y Z R H k L := by
  by_cases b:s.length≤k
  · refine ⟨[],by simp,by simp,by simp,by simp,by simp,?_⟩
    have z := Nat.le_trans (sides q.gr).2.2 (show s.length^2≤k*s.length by
      rw [Nat.pow_two];exact Nat.mul_le_mul_right _ b)
    have := Nat.mul_le_mul_left (2*H) z
    grind
  by_cases r:Strong s t H
  · refine ⟨[(s,t)],?_,?_,?_,?_,?_,?_⟩
    · simpa using q.gr.nv
    · simpa using q.gr.nd
    · intro l m
      rw [List.mem_singleton.mp m]
      exact ⟨.refl _,.refl _⟩
    · intro l m
      rw [List.mem_singleton.mp m]
      exact ⟨q,r⟩
    · intro l m
      rw [List.mem_singleton.mp m]
      exact ⟨Nat.lt_of_not_ge b,fun _=>used_of_strong q r (show 2≤s.length by omega)⟩
    simp
    omega
  unfold Strong at r
  obtain ⟨P,m⟩ := Classical.not_forall.mp r
  obtain ⟨g₁,h₁,g₂,h₂⟩ := Wave.loss (Abel.cntSplit s P) (Nat.lt_of_not_ge m)
  obtain ⟨L,p⟩ := sections (Wave.slice q P) H k pk
  obtain ⟨G,r⟩ := sections (Wave.slice q (fun i=>¬P i)) H k pk
  exact ⟨L++G,both P (Nat.lt_of_not_ge m) p r⟩
termination_by s.length
decreasing_by
  · exact h₁
  · exact h₂

/-- Inside one original stamp cell, retain only supporting labels and
then split. In particular these are actual sublists, not quotients or
newly realized diagrams. -/
theorem cell_sections (q:Raw s t x y Z (A:K)) (pa:0<A)
    (d:P.Sublist t) (ok:∀f∈P,AtMark s t x y Z (A:K) H f)
    (m:Nat) (pm:0<m)
    (locality:∀e∈P,∀f∈P,Near m (stamp s t x y (Z e)) (stamp s t x y (Z f)))
    (G k:Nat) (pk:0<k) :
    (support s P).length≤budget A H*m ∧
      ∃L:List (Piece V), Partition (support s P) P x y Z (A:K) G k L := by
  have ar : Arena s t x y Z A 1 := ⟨q.gr,q.sh,q.gp,q.bx,pa,.refl⟩
  refine ⟨?_,sections (support_raw ar q.th d) G k pk⟩
  by_cases z:P=[]
  · have v : support s P=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i m
      obtain ⟨_,f,h,_⟩ := mem.mp m
      exact List.ne_nil_of_mem h z
    simp [v]
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil _ z
  obtain ⟨E,_,b,l⟩ := listeners q.th ok m pa pm (locality e m)
  refine Nat.le_trans ((cell q.gr.nv).length_le_of_subset ?_) b
  intro i u
  obtain ⟨v,f,h,g⟩ := mem.mp u
  have y' := q.sh f (d.subset h) _ g
  exact l _ h _ h _ v (by unfold Radar.meets Radar.val;grind)

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.sections
#print axioms Aperture101.Burst.Meter.cell_sections
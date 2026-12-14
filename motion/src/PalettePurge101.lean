import PaletteCrown101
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

def Used (P : List (Quad V)) (i : V) := ∃e∈P, attends e i

def support (s : List V) (P : List (Quad V)) := part s (Used P)

def far (x : V→K) (P : List (Quad V)) (i j : V) :=
  Used P i ∧ Used P j ∧ 1≤rad (x j-x i)

theorem away (ar : Arena s t x y Z A H) (m : e∈t) (i : V) :
    ∃p:V×V,attends e p.1 ∧ attends e p.2 ∧ p.1 ≠ p.2 ∧
      1≤rad (x p.1-x i) ∧ 1≤rad (x p.2-x i) := by
  have a : attends e e.a := .inl rfl
  have b : attends e e.b := .inr (.inl rfl)
  have c : attends e e.c := .inr (.inr (.inl rfl))
  have d : attends e e.d := .inr (.inr (.inr rfl))
  have gap := ar.gap _ m _ m
  simp only [dots] at gap
  by_cases l : x e.b+1 ≤ x i
  · exact ⟨(e.a,e.b),a,b,by simp only;unfold rad;grind⟩
  by_cases q : x i+1 ≤ x e.c
  · exact ⟨(e.c,e.d),c,d,by simp only;unfold rad;grind⟩
  exact ⟨(e.a,e.d),a,d,by simp only;unfold rad;grind⟩

theorem fan (ar : Arena s t x y Z A H) (l : P.Sublist t) (h : Used P i) :
    P.length ≤ (part s (far x P i)).length*(part s (far x P i)).length := by
  let D := part s (far x P i)
  have p (e : Quad V) : ∃z:V×V, e∈P → z.1∈D ∧ z.2∈D ∧
      attends e z.1 ∧ attends e z.2 ∧ z.1≠z.2 := by
    by_cases m : e∈P
    · have q := l.subset m
      obtain ⟨z,a,b,d,u,v⟩ := away ar q i
      exact ⟨z,fun _=>⟨mem.mpr ⟨incident_mem ar.graph q a,h,⟨e,m,a⟩,u⟩,
        mem.mpr ⟨incident_mem ar.graph q b,h,⟨e,m,b⟩,v⟩,a,b,d⟩⟩
    exact ⟨(i,i),fun z=>(m z).elim⟩
  let F := fun e=>choose (p e)
  have spec (e) (m:e∈P) : (F e).1∈D ∧ (F e).2∈D ∧
      attends e (F e).1 ∧ attends e (F e).2 ∧ (F e).1≠(F e).2 := choose_spec (p e) m
  have fold (L : List V) : (pairs L D).length=L.length*D.length := by
    induction L with
    | nil=>simp [pairs]
    | cons i l ih =>
      unfold pairs at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  refine Nat.le_trans (fit (T:=pairs D D) (f:=F) (l.nodup ar.graph.nd) ?_ ?_) (Nat.le_of_eq (fold D))
  · intro e m
    exact pair_in (spec _ m).1 (spec _ m).2.1
  intro e m f q eq
  obtain ⟨a,b,d⟩ := (spec _ m).2.2
  obtain ⟨c,v,_⟩ := (spec _ q).2.2
  rw [eq] at a b d
  exact two_labels ar.graph ar.shines ar.gap (l.subset m) (l.subset q) a c b v d

theorem factoring {I:Type} (L:List I) (f:I→Nat) (n:Nat) :
    mass L (fun i=>n*f i)=n*mass L f := by
  induction L with
  | nil => simp [CapAD101.mass_nil]
  | cons i l ih => rw [CapAD101.mass_cons,CapAD101.mass_cons,ih,Nat.mul_add]

theorem gated {I:Type} (L:List I) (g:I→Prop) (f:I→Nat) :
    mass (part L g) f=mass L (fun i=>if g i then f i else 0) := by
  induction L with
  | nil => simp [part,CapAD101.mass_nil]
  | cons i l ih =>
    unfold part at *
    by_cases h:g i <;> simp [h,CapAD101.mass_cons,ih]

theorem rate (ar : Arena s t x y Z A H) (l : P.Sublist t)
    (thin : n*n*P.length ≤ (support s P).length*(support s P).length) :
    n*P.length ≤ mass s (fun i=>mass s (fun j=>tick (far x P i j))) := by
  let u := support s P
  let c := fun i=>mass s fun j=>tick (far x P i j)
  by_cases b : P=[]
  · simp [b]
  have a : 0<u.length := by
    obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil P b
    have q : attends e e.a := .inl rfl
    exact List.length_pos_of_mem (a:=e.a)
      (mem.mpr ⟨incident_mem ar.graph (l.subset h) q,e,h,q⟩)
  have q (i) (m:i∈u) : n*P.length ≤ u.length*c i := by
    have f : P.length ≤ c i*c i := by
      unfold c
      rw [Harvest.mtick]
      exact fan ar l (mem.mp m).2
    apply Nat.mul_self_le_mul_self_iff.mp
    have p := Nat.mul_le_mul thin f
    rw [show n*P.length * (n*P.length) = n*n*P.length * P.length by ac_rfl,
      show u.length*c i * (u.length*c i) = u.length*u.length * (c i*c i) by ac_rfl]
    exact p
  have z := mass_mono (s:=u) (f:=fun _=>n*P.length) (g:=fun i=>u.length*c i) q
  rw [mass_const,factoring] at z
  refine Nat.le_trans (Nat.le_of_mul_le_mul_left z a) ?_
  unfold u support
  rw [gated]
  apply mass_mono
  intro i _
  change (if Used P i then c i else 0) ≤ c i
  grind

variable {I : Type} {pages : I→List (Quad V)} {owner : I→Quad V}
  {L : List I} {B : List (Quad V)} {h : Quad V→K} {δ:K} {M:Nat}

theorem issued {D : Type} (L : List I) (B : List D) (owner : I→D)
    (p : I→Prop) (q : D→Prop)
    (n : Nat) (bound : ∀b∈B,(part L (fun i=>owner i=b)).length ≤ n)
    (on : ∀i∈L,p i → owner i∈B ∧ q (owner i)) :
    (part L p).length ≤ (part B q).length*n := by
  rw [←Harvest.mtick,←mass_const]
  have low : mass L (fun i=>tick (p i)) ≤
      mass L (fun i=>mass (part B q) (fun b=>tick (owner i=b))) := by
    apply mass_mono
    intro i m
    rw [Harvest.mtick]
    by_cases a : p i
    · have z := on _ m a
      have l : 0<(part (part B q) (fun b=>owner i=b)).length :=
        List.length_pos_of_mem (mem.mpr ⟨mem.mpr z,rfl⟩)
      simp only [tick,if_pos a]
      exact l
    simp [tick,a]
  rw [Harvest.flip] at low
  refine Nat.le_trans low (mass_mono ?_)
  intro b m
  rw [Harvest.mtick]
  exact bound _ (mem.mp m).1

structure Pieces (t : List (Quad V)) (Z : Quad V→K×K) (B : List (Quad V))
    (h : Quad V→K) (δ:K) (L:List I) (pages:I→List (Quad V)) (owner:I→Quad V) (M:Nat) : Prop where
  sub : ∀l∈L, (pages l).Sublist t
  live : ∀l∈L, owner l∈B
  cover : ∀l∈L, ∀f∈pages l, ClosePair Z (owner l) f (2*(δ*h (owner l)))
  multiplicity : ∀b∈B,(part L (fun l=>owner l=b)).length≤M

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pieces.limit (cr : Crown s t P B x y Z h A H N k δ)
    (p : Pieces t Z B h δ L pages owner M)
    (bd : 2*(2+8*(A:K)*1)*(flap A:K)*δ≤1) (hi : i∈s) (j : V) :
    (part L fun l=>far x (pages l) i j).length ≤ strips A (flap A)*M := by
  by_cases d : 1≤rad (x j-x i)
  · let q := fun e=> residual x y Z e i ≤ (flap A:K)*(δ*h e) ∧
        residual x y Z e j ≤ (flap A:K)*(δ*h e)
    have hit (l) (m:l∈L) (r) (a : Used (pages l) r) :
        residual x y Z (owner l) r ≤ (flap A:K)*(δ*h (owner l)) := by
      obtain ⟨f,n,v⟩ := a
      exact (cr.collar _ (p.live _ m) _ ((p.sub _ m).subset n) (p.cover _ m _ n) _ v).2
    have fee := issued L B owner (fun l=>far x (pages l) i j) q M p.multiplicity
      (fun l m v=>⟨p.live _ m,hit _ m _ v.1,hit _ m _ v.2.1⟩)
    have cap := cr.aperture 1 (by decide) (by rw [show ((1:Nat):K)=1 by grind]; exact bd) _ hi j (by rw [show ((1:Nat):K)=1 by grind,Semiring.one_mul];exact d)
      (part B q) (cell cr.clean) (fun _ m=>(mem.mp m).1) (fun _ m=>(mem.mp m).2)
    rw [Nat.mul_one] at cap
    exact Nat.le_trans fee (Nat.mul_le_mul_right _ cap)
  have none : part L (fun l=>far x (pages l) i j) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun _ m=>d (mem.mp m).2.2.2
  simp [none]

theorem Pieces.purge (ar : Arena s t x y Z A H) (cr : Crown s t P B x y Z h A H N k δ)
    (p : Pieces t Z B h δ L pages owner M)
    (bd : 2*(2+8*(A:K)*1)*(flap A:K)*δ≤1) (n:Nat) :
    n*mass (part L (fun l=> n*n*(pages l).length ≤
      (support s (pages l)).length*(support s (pages l)).length))
      (fun l=>(pages l).length) ≤ s.length*s.length*(strips A (flap A)*M) := by
  rw [←factoring,gated]
  refine Nat.le_trans (m:=mass L
    (fun l=>mass s (fun i=>mass s (fun j=>tick (far x (pages l) i j))))) ?_ ?_
  · apply mass_mono
    intro l m
    split
    · rename_i h
      exact rate ar (p.sub _ m) h
    exact Nat.zero_le _
  rw [Harvest.flip]
  rw [Nat.mul_assoc,←mass_const]
  apply mass_mono
  intro i m
  rw [Harvest.flip,←mass_const]
  apply mass_mono
  intro j _
  rw [Harvest.mtick]
  exact p.limit cr bd m j

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.Pieces.purge
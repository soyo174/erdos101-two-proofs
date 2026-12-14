import PaletteListen101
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
variable {E S : List V} {U L B : List (Quad V)} {G : Nat} {h : Quad V→K} {δ:K}
variable {I : Type} {a : I→Quad V} {pages:I→List (Quad V)}
  {F:List I} {M:Nat}

/-- Reserve a list of indices without distinguishing repeated appearances. -/
private theorem unique_entries (t:List I) :
    ∃l:List I,l.Nodup ∧ ∀i,i∈l ↔ i∈t := by
  induction t with
  | nil => exact ⟨[],by simp⟩
  | cons a t ih =>
    obtain ⟨u,n,p⟩ := ih
    by_cases h : a∈u
    · refine ⟨u,n,?_⟩
      intro i
      rw [List.mem_cons,←p]
      grind
    exact ⟨a::u,List.nodup_cons.mpr ⟨h,n⟩,fun _=>by rw [List.mem_cons,List.mem_cons,p]⟩

def cellAt (m:Nat) (p:Point) : Point := (p.1/m,p.2/m)

def three (n:Nat) := [n-1,n,n+1]

def blockAt (m:Nat) (p:Point) := pairs (three (p.1/m)) (three (p.2/m))

private theorem neighbors (pm:0<m) {x y:Nat} (h : Close m x y) : y/m∈three (x/m) := by
  have u := Nat.div_le_div_right (c:=m) h.1
  have v := Nat.div_le_div_right (c:=m) h.2
  rw [Nat.add_div_right _ pm] at u v
  have tiny (a b:Nat) (l:a≤b+1) (r:b≤a+1) : b∈three a := by
    simp [three]
    omega
  exact tiny _ _ u v

theorem nearby {p q:Point} (pm:0<m) (hk:k≤m) (h:Near k p q) :
    cellAt m q ∈ blockAt m p := by
  have l := h.1
  have r := h.2
  unfold Close at l r
  exact pair_in (neighbors pm (by unfold Close;omega)) (neighbors pm (by unfold Close;omega))

private theorem count_block (m:Nat) (p:Point) : (blockAt m p).length=9 := by
  simp [blockAt,three,pairs]

private theorem stack_size {J:Type} (L : List I) (f:I→List J)
    (p:∀i∈L,(f i).length≤M) : (L.flatMap f).length≤L.length*M := by
  induction L with
  | nil=>simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm _ M]
    exact Nat.add_le_add (p _ (by simp)) (ih (fun _ m=>p _ (List.mem_cons.mpr (.inr m))))

structure Parcel (t U B : List (Quad V)) (Z : Quad V→K×K) (h:Quad V→K)
    (δ:K) (F:List (Quad V×I)) (pages:Quad V×I→List (Quad V)) (badge:Quad V→I) (M:Nat) : Prop where
  pieces : Pieces t Z B h δ F pages Prod.fst (9*M)
  clean : F.Nodup
  partition : ∀e∈U,∃l∈F,e∈pages l
  unique : ∀l∈F,∀j∈F,∀e,e∈pages l → e∈pages j → l=j
  one : ∀l∈F,∀e∈pages l, e∈U ∧ badge e=l.2
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem parcel {q : Quad V→Point} {badge : Quad V→I} {pile : Point→List I}
    (c:Crown s t U B x y Z h A H N k δ) (ut : U.Sublist t)
    (pm:0<m) (hk:k≤m) (cap : ∀p,(pile p).length≤M)
    (near : ∀e∈B,∀f∈U,ClosePair Z e f (2*(δ*h e)) → Near k (q e) (q f))
    (ticket : ∀f∈U, badge f∈pile (cellAt m (q f))) :
    ∃F:List (Quad V×I),∃pages:Quad V×I→List (Quad V), Parcel t U B Z h δ F pages badge M := by
  have owner (f : Quad V) : ∃e,f∈U → e∈B ∧ ClosePair Z e f (2*(δ*h e)) := by
    by_cases b:f∈U
    · obtain ⟨e,h,q⟩ := c.cover _ b
      exact ⟨e,fun _=>⟨h,q⟩⟩
    exact ⟨f,fun u=>(b u).elim⟩
  let index := fun f=>(choose (owner f),badge f)
  have gift (f) (m:f∈U) : (index f).1∈B ∧ ClosePair Z (index f).1 f (2*(δ*h (index f).1)) :=
    choose_spec (owner f) m
  obtain ⟨F,n,mf⟩ := unique_entries (U.map index)
  let pages := fun l=>part U fun f=> index f=l
  refine ⟨F,pages,⟨?_,?_,?_,?_⟩,n,?_,?_,?_⟩
  · exact fun _ _=>List.Sublist.trans List.filter_sublist ut
  · intro l n
    obtain ⟨f,g,rfl⟩ := List.mem_map.mp ((mf _).mp n)
    exact (gift _ g).1
  · intro l _ f z
    obtain ⟨g,h⟩ := mem.mp z
    rw [←h]
    exact (gift _ g).2
  · intro e _
    let D := (blockAt m (q e)).flatMap pile
    have size : D.length ≤ 9*M := by
      have q' := stack_size (blockAt m (q e)) pile (fun i _=>cap i)
      rwa [count_block] at q'
    refine Nat.le_trans (fit (f:=Prod.snd) (cell n) ?_ ?_) size
    · intro l g
      obtain ⟨a,d⟩ := mem.mp g
      obtain ⟨f,z,rfl⟩ := List.mem_map.mp ((mf _).mp a)
      have v := gift _ z
      have u := nearby pm hk (near _ v.1 _ z v.2)
      change (index f).1=e at d
      rw [d] at u
      exact List.mem_flatMap.mpr ⟨_,u,ticket _ z⟩
    intro l g l' g' s
    exact Prod.ext ((mem.mp g).2.trans (mem.mp g').2.symm) s
  · intro f p
    exact ⟨index f,(mf _).mpr (List.mem_map.mpr ⟨f,p,rfl⟩),mem.mpr ⟨p,rfl⟩⟩
  · intro l _ j _ e u v
    exact (mem.mp u).2.symm.trans (mem.mp v).2
  intro l _ e m
  obtain ⟨u,v⟩ := mem.mp m
  exact ⟨u,congrArg Prod.snd v⟩

def dense (s:List V) (n m:Nat) (l:List (Quad V)) :=
  (support s l).length*(support s l).length < n*n*l.length ∧ m≤l.length

private theorem forms {pages:I→List (Quad V)} (D:List I) (U:List (Quad V))
    (nd:U.Nodup) (all : ∀f∈U,∃l∈D,f∈pages l) :
    U.length ≤ mass D (fun l=>(pages l).length) := by
  have wd : U.length ≤ mass U (fun f=>mass D (fun l=>tick (f∈pages l))) := by
    have hi : mass U (fun _=>1) ≤ mass U (fun f=>mass D (fun l=>tick (f∈pages l))) := by
      apply mass_mono
      intro f m
      obtain ⟨l,u,e⟩ := all _ m
      rw [Harvest.mtick]
      exact List.length_pos_of_mem (mem.mpr ⟨u,e⟩)
    rwa [mass_const,Nat.mul_one] at hi
  rw [Harvest.flip] at wd
  refine Nat.le_trans wd (mass_mono ?_)
  intro l m
  rw [Harvest.mtick]
  exact (cell nd).length_le_of_subset (fun _ g=>(mem.mp g).2)

private theorem prices (s:List V) (n m:Nat) (L:List I) (pages:I→List (Quad V)) :
    mass L (fun l=>(pages l).length) ≤
      mass (part L (fun l=>dense s n m (pages l))) (fun l=>(pages l).length) +
      mass (part L (fun l=>n*n*(pages l).length ≤
        (support s (pages l)).length*(support s (pages l)).length))
        (fun l=>(pages l).length) + L.length*m := by
  induction L with
  | nil=>simp [CapAD101.mass_nil]
  | cons i l ih =>
    rw [CapAD101.mass_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [part,List.filter_cons] at *
    split <;> split <;> try simp only [CapAD101.mass_cons]
    all_goals unfold dense at *; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pieces.total (p : Pieces t Z B h δ F pages a M) : F.length ≤ B.length*M := by
  have e := issued F B a (fun _=>True) (fun _=>True) M p.multiplicity
    (fun _ m _=>⟨p.live _ m,trivial⟩)
  have aux {A:Type} (u:List A) : part u (fun _=>True) = u :=
    List.filter_eq_self.mpr (fun _ _=>by simp)
  rwa [aux F,aux B] at e

theorem Pieces.refine_size (ar : Arena s t x y Z A H) (cr : Crown s t U B x y Z h A H N k δ)
    (p : Pieces t Z B h δ F pages a M)
    (bd : 2*(2+8*(A:K)*1)*(flap A:K)*δ≤1)
    (ut:U.Sublist t) (all : ∀f∈U,∃l∈F,f∈pages l) (n m:Nat) :
    let D := part F (fun l=>dense s n m (pages l))
    n*(k*k)*U.length ≤ n*(k*k)*mass D (fun l=>(pages l).length) +
      (k*k)*(s.length*s.length*(strips A (flap A)*M)) +
      (n*m*M)*(toll2 A H N*t.length) := by
  intro D
  have u := forms F U (ut.nodup ar.graph.nd) all
  have g := Nat.mul_le_mul_left (n*(k*k)) (Nat.le_trans u (prices s n m F pages))
  rw [Nat.mul_add,Nat.mul_add] at g
  refine Nat.le_trans g (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ?_) ?_)
  · rw [Nat.mul_comm n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (p.purge ar cr bd n)
  · have z := Nat.mul_le_mul_left (n*(k*k)) (Nat.mul_le_mul_right m p.total)
    refine Nat.le_trans z ?_
    rw [show n*(k*k)*(B.length*M*m)=n*m*M*(B.length*(k*k)) by ac_rfl]
    exact Nat.mul_le_mul_left _ cr.count

end
end Aperture101.Burst.Meter
#print axioms Aperture101.Burst.Meter.parcel
#print axioms Aperture101.Burst.Meter.Pieces.refine_size
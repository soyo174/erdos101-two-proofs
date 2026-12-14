import ApertureHarvest101
import ApertureCrate101
/- Recovering the actual coordinates by line construction of depth two. -/
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]
open CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
variable {s k v F : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {S : K → Prop} {l : List K} {e f : Quad V} {i : V} {d : Nat}

def nearEnd (i : V) (e : Quad V) := if i=e.a then e.b else e.a
def farEnd (i : V) (e : Quad V) := if i=e.a ∨ i=e.b then e.c else e.b

theorem ends_info (ne : CapAD101.proper e) (i : V) :
    attends e (nearEnd i e) ∧ attends e (farEnd i e) ∧
    i≠nearEnd i e ∧ i≠farEnd i e ∧ nearEnd i e≠farEnd i e := by
  simp only [CapAD101.proper,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    _root_.not_or,List.nodup_nil,and_true] at ne
  unfold attends nearEnd farEnd;grind

def sight (t : List (Quad V)) (k : List V) (i : V) :=
  Harvest.both (pencil t) nearEnd farEnd k i

theorem two_mem {u : List A} (q : 2 ≤ u.length) (d' : u.Nodup) :
    ∃ e ∈ u, ∃ f∈u, e≠f := by
  cases u with
  | nil => simp at q
  | cons i u =>
    cases u with
    | nil => simp at q
    | cons j u =>
      exact ⟨i,by simp,j,by simp,fun eq => (List.nodup_cons.mp d').1
        (List.mem_cons.mpr (.inl eq))⟩

def Made (S : K→Prop) (l : List K) (x y : V→K) (d : Nat) (i : V) :=
  Tin S l d (x i) ∧ Tin S l d (y i)

theorem coords {p q a b : K} (pv : Tin S l d p) (qv : Tin S l d q)
    (av : Tin S l d a) (bv : Tin S l d b) (u w : K) (h : p≠q)
    (sa : a=u*p+w) (sb : b=u*q+w) :
    Tin S l (4*d) u ∧ Tin S l (6*d) w := by
  have mu := (av.sub bv).mul ((pv.sub qv).inv (by grind))
  rw [show (a-b)*(p-q)⁻¹=u by grind, show d+d+(d+d)=4*d by omega] at mu
  have mw := av.sub (mu.mul pv)
  rw [show a-u*p=w by grind,show d+(4*d+d)=6*d by omega] at mw
  exact ⟨mu,mw⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem choose_rulers (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) {n L : Nat} (size : s.length≤n)
    (p : 0<s.length) (dp : 0 < d) (dn : n ≤ L*d)
    (big : 2*L ≤ n.sqrt) (lp : 0<L) (deg : ∀ i∈s, 2*d≤(pencil t i).length) :
    ∃ k : List V, k ⊆ s ∧ k.length ≤ Harvest.bill L n ∧ ∃ v ⊆ s,
      (∀ i∈v, 2 ≤ (sight t k i).length) ∧ (∀ i∈s, 2 ≤ (sight t v i).length) := by
  have ok i e (he : e∈pencil t i) := ends_info (g.g.properE _ (Net.mem.mp he).1) i
  have share i e (he : e∈pencil t i) f (hf : f∈pencil t i) (j : V) :=
    two_labels (j:=j) g sh sep (Net.mem.mp he).1 (Net.mem.mp hf).1
      (Net.mem.mp he).2 (Net.mem.mp hf).2
  have data : Harvest.Grid s (pencil t) nearEnd farEnd := by
    refine ⟨g.nv,fun _ _ => Net.cell g.nd,?_,?_,?_,?_⟩
    · exact fun i _ e he => incident_mem g (Net.mem.mp he).1 (ok i e he).1
    · exact fun i _ e he => incident_mem g (Net.mem.mp he).1 (ok i e he).2.1
    · intro i _ e he f hf same
      exact share i e he f hf _ (ok i e he).1 (same.symm ▸ (ok i f hf).1) (ok i e he).2.2.1
    · intro i _ e he f hf same
      exact share i e he f hf _ (ok i e he).2.1 (same.symm ▸ (ok i f hf).2.1) (ok i e he).2.2.2.1
  refine data.depth_two size p dp dn big lp deg ?_
  intro i _ e he f hf same
  exact share i e he f hf _ (ok i e he).1 (same.symm ▸ (ok i f hf).2.1) (ok i e he).2.2.1


theorem own (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x)
    (prior : ∀ j ∈ k, Made S l x y d j) (full : 2 ≤ (sight t k i).length) :
    Made S l x y (30*d) i := by
  have step e (he : e∈sight t k i) :
      e∈t ∧ attends e i ∧ Tin S l (4*d) (Z e).1 ∧ Tin S l (6*d) (Z e).2 := by
    obtain ⟨m,h1,h2⟩ := Net.mem.mp he
    obtain ⟨m',hi⟩ := Net.mem.mp m
    obtain ⟨c,v,_,_,z⟩ := ends_info (g.g.properE _ m') i
    have rank := order sep m'
    have ne : x (nearEnd i e) ≠ x (farEnd i e) := by
      unfold nearEnd farEnd;grind
    obtain ⟨p,q⟩ := prior _ h1
    obtain ⟨a,b⟩ := prior _ h2
    exact ⟨m',hi,coords p a q b _ _ ne (sh e m' _ c) (sh e m' _ v)⟩
  obtain ⟨e,he,f,hf,ne⟩ := two_mem full (Net.cell (Net.cell g.nd))
  obtain ⟨m,hi,s1,b1⟩ := step e he
  obtain ⟨w,h',s2,b2⟩ := step f hf
  have neq : (Z e).1-(Z f).1 ≠ 0 :=
    fun h => ne (equal_gradient g sh m w hi h' (by grind))
  have p := sh e m i hi
  have q := sh f w i h'
  have xx := (b2.sub b1).mul ((s1.sub s2).inv neq)
  rw [show ((Z f).2-(Z e).2)*((Z e).1-(Z f).1)⁻¹=x i by grind,
      show 6*d+6*d+(4*d+4*d)=20*d by omega] at xx
  have yy := (s1.mul xx).add b1
  rw [←p,show 4*d+20*d+6*d=30*d by omega] at yy
  exact ⟨xx.bump (by omega),yy⟩

def controls (k : List V) (x y : V→K) := k.map x ++ k.map y

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem control_size (k : List V) (x y : V→K) : (controls k x y).length=2*k.length := by
  unfold controls;rw [List.length_append,List.length_map,List.length_map];omega

/-- Coordinates result from two rounds of intersecting distinct known lines.
The same selected controls work over every base; no uniform margin is used. -/
theorem ruler_chart (g : FrameGraph s t (point x y)) (sh : Net.Shines t x y Z)
    (sep : Gap Net.dots t x) {n L : Nat} (size : s.length≤n)
    (p : 0<s.length) (dp : 0 < d) (dn : n ≤ L*d)
    (big : 2*L ≤ n.sqrt) (lp : 0<L) (deg : ∀ i∈s, 2*d≤(pencil t i).length) :
    ∃ k : List V, k ⊆ s ∧ k.length ≤ Harvest.bill L n ∧ ∀ S : K→Prop,
      ∀ i∈s, Made S (controls k x y) x y 900 i := by
  obtain ⟨k,hk,b,v,_,one,two⟩ := choose_rulers g sh sep size p dp dn big lp deg
  refine ⟨k,hk,b,?_⟩
  intro T
  have make i (hi : i ∈ k) : Made T (controls k x y) x y 1 i := by
    exact ⟨Tin.var (List.mem_append.mpr (.inl (List.mem_map_of_mem hi))),
      Tin.var (List.mem_append.mpr (.inr (List.mem_map_of_mem hi)))⟩
  have first := fun j h => own g sh sep make (one j h)
  exact fun i hi => own g sh sep first (two i hi)

end
end Aperture101.Trace

import ApertureRibbon101
/- Finite polynomial records on all children may be localized jointly at arbitrary accuracy. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

def Markers (t:List (Quad V)) (q:Quad V→V) (w:Quad V→K×K) (h k:Nat) (M:Nat→Quad V→K):=
  ∀i<k,∀r:K,Informs t q w h [fun e=>M i e≤r]

def Pulses (t:List (Quad V)) (w:Quad V→K×K) (h k:Nat) (M:Nat→Quad V→K):=
  Markers t Quad.a w h k M ∧ Markers t Quad.b w h k M

def requests (M:Nat→Quad V→K) (k:Nat) (l:List K) :=
  ((List.range k).flatMap fun i => l.map (fun r e=>M i e≤r))

omit [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem requested {l:List K} (a:Markers t q w h k M) :
    Informs t q w (h*(requests M k l).length) (requests M k l):=by
  apply inform_all
  intro P e
  obtain ⟨j,m,i⟩:=List.mem_flatMap.mp e
  obtain ⟨r,_,rfl⟩:=List.mem_map.mp i
  exact a _ (List.mem_range.mp m) r

omit [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pulses.restrict (p:Pulses t w h k M) (s:v⊆t) : Pulses v w h k M:=
  ⟨fun _ hi c=>(p.1 _ hi c).sub s,fun _ hi c=>(p.2 _ hi c).sub s⟩

omit [Field K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
omit [LT K] in
theorem requests_length (k:Nat) (M:Nat→Quad V→K) (l:List K) :
    (requests M k l).length=k*l.length:=by
  induction k with
  | zero=>simp [requests]
  | succ n ih=>
    unfold requests at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.add_mul]

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem serial.sub (p:serial t w Z) (g:v⊆t):serial v w Z:=
  p.imp (fun q _ i _ j=>q _ (g i) _ (g j)) (fun q _ i _ j=>q _ (g i) _ (g j))

theorem isolate (cg:Cages V K) (cp:Supremum K) (R:K) (e:0<ε) (J D k h:Nat) (d:0<D) :
    ∃b:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {Z w:Quad V→K×K} {M:Nat→Quad V→K},
      Raw s t x y Z T → serial t w Z → s.length^2≤D*t.length → b≤s.length →
      Pulses t w h k M → (∀e∈t,∀i<k,Box R (M i e)) →
      ∃(U:List V) (F:List (Quad V)) (f:Quad V),U.Sublist s ∧ F.Sublist t ∧ f∈F ∧
        Raw U F x y Z T ∧ J≤U.length ∧ U.length^2≤Day.cost D*F.length ∧
        ∀e∈F,∀i<k,Box ε (M i e-M i f) := by
  obtain ⟨l,p⟩:=gauges cp R e
  let m:=J+24*(2*D)*J+16
  refine ⟨m+4*D*(h*(k*l.length))*(2*(16*m)+1),?_⟩
  intro s t x y Z w M g o n j b u
  obtain ⟨U,F,r,z,gr,th,y₀,c,v⟩:=enclosure cg g.gr g.th g.sh n d o
    (requested (l:=l) b.1) (requested b.2)
    (m:=m) (by unfold m;omega) (by omega) (by rw [requests_length];omega)
  have pos:0<U.length^2:=Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by unfold m;omega)) y₀)
  have ne:0<F.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le pos c)
  have i:J≤U.length:=by
    apply Nat.le_of_not_gt
    intro low
    have b:U.length<m:=by unfold m;omega
    have c:24*(2*D)*U.length<m:=by
      have:=Nat.mul_le_mul_left (24*(2*D)) (Nat.le_of_lt low)
      unfold m;omega
    have r:=Nat.mul_lt_mul_of_lt_of_le c (Nat.le_of_lt b) (by unfold m;omega)
    rw [Nat.mul_assoc,←Nat.pow_two,←Nat.pow_two] at r
    omega
  obtain ⟨f,t'⟩:=List.exists_mem_of_ne_nil F (by intro t;rw [t] at ne;simp at ne)
  refine ⟨U,F,f,r,z,t',⟨gr,th,fun _ i=>g.sh _ (z.subset i),fun _ i _ j=>
    g.gp _ (z.subset i) _ (z.subset j),fun _ i=>g.bx _ (r.subset i)⟩,i,c,?_⟩
  intro e a i u'
  apply p _ _ (u e (z.subset a) _ u') (u f (z.subset t') _ u')
  intro m b
  exact v e a f t' _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr u',List.mem_map_of_mem b⟩)

end
end Aperture101.Glint

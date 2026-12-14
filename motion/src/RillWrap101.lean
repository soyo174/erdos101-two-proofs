import RillOmit101
namespace Array101.Rill
open Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}

def spare (k:Nat) (x:V→K) (L:List K) (e:Quad V) :=
  x (pick k .A e)∉L ∧ x (pick k .B e)∉L ∧ x (pick k .C e)∉L

theorem choice (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (k:Nat) (R:K) (d Q:Nat):
    ∃n:Nat,∀{t:List (Quad V)} {x:V→K} {A:Ultra} {X Y:Nat→V→K}
      {W:Nat→Quad V→K×K} {δ:K}, n≤t.length → Tide A R d t x X Y W →
      (∀e∈t,x (pick k .D e)=δ) → A.p (fun r=>∀M:V→List K,(∀v,(M v).length≤Q) →
        ∃l:List (Quad V),l.Sublist t ∧ t.length≤2*l.length ∧
        ∀e∈l,spare k (X r) (M (pick k .D e)) e):=by
  obtain ⟨a,f⟩:=rare_read law bar cp (spin_ne k (by simp : Role.D≠.A)) R d Q
  obtain ⟨b,g⟩:=rare_read law bar cp (spin_ne k (by simp : Role.D≠.B)) R d Q
  obtain ⟨c,h⟩:=rare_read law bar cp (spin_ne k (by simp : Role.D≠.C)) R d Q
  refine ⟨a+b+c,?_⟩
  intro t x A X Y W δ N r fix
  have p (e) (he:e∈t) (f) (hf:f∈t) : x (pick k .D e)=x (pick k .D f) :=
    (fix _ he).trans (fix _ hf).symm
  refine A.more (A.both (f (by omega) r p) (A.both (g (by omega) r p) (h (by omega) r p))) ?_
  exact fun _ q=>cloak q.1 q.2.1 q.2.2

omit [Field K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem matching (i:V) (p:i∈file t j y m (j e)) : file t j y m i=file t j y m (j e):=by
  obtain ⟨f,h,rfl⟩:=bank_in.mp p
  have q:= (select_in (select_in h).2).2
  unfold file page slot
  rw [q]

def kit (k m D:Nat) (R:K) (x y:V→K) (w:Quad V→K×K)
    (s:List V) (t:List (Quad V)) (L:List (K×K)) (F:List (K×K)→List K) :=
  Raw s t x y w R ∧ m*m≤D*t.length ∧ s.length≤D*m ∧ L.length≤D*m ∧
    ∀e∈t,sky x y (pick k .D e)∈L ∧ spare k x (F L) e

def width (d M:Nat) := 8*rate d+4*limit d M+M+1

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem equip {F:List (K×K)→List K} {deck:V→List V}
    (r:Raw s t x y w R) (u:l.Sublist t) (m:Nat) (mp:0<m)
    (g:Group l (pick k .A) (pick k .B) (pick k .C) (pick k .D) deck (rate d) (limit d M) m)
    (pay:∀i,(deck i).length≤M*m)
    (equal:∀i e,i∈deck (pick k .D e)→deck i=deck (pick k .D e))
    (block:∀e∈l,spare k x (F ((deck (pick k .D e)).map (sky x y))) e) :
    ∃u:List V,∃L:List (K×K),kit k m (width d M) R x y w u l L F:=by
  have b (i:Role):(bank l (pick k i)).length≤limit d M*m:=by
    cases i
    · exact g.one
    · exact g.two
    · exact g.three
    · exact g.four
  obtain ⟨U,h,p⟩:=pack (r.restrict u) b
  obtain ⟨e,z⟩:=List.exists_mem_of_length_pos
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos mp mp) g.mass))
  refine ⟨U,(deck (pick k .D e)).map (sky x y),h,
    Nat.le_trans g.mass (Nat.mul_le_mul_right _ (by unfold width;omega)),?_,?_,?_⟩
  · rw [←Nat.mul_assoc] at p
    exact Nat.le_trans p (Nat.mul_le_mul_right _ (by unfold width;omega))
  · rw [List.length_map]
    exact Nat.le_trans (pay _) (Nat.mul_le_mul_right _ (by unfold width;omega))
  intro f i
  have q:=g.gather _ z _ i
  exact ⟨List.mem_map.mpr ⟨_,q,rfl⟩,by rw [←equal _ _ q];exact block _ i⟩

end
end Array101.Rill
#print axioms Array101.Rill.choice
#print axioms Array101.Rill.equip

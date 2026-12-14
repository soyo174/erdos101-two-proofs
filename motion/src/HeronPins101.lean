import HeronHub101
namespace Array101.Heron
open Array101.Wave Array101.Bird
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
open Aperture101.Motion
open Aperture101.Trace Aperture101.Drift Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K]
  {s : List V} {t l : List (Quad V)} {a b c : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
  {e f:Quad V} {i j:Role} {p q r:V}
  {S:K→Prop} {D P:Pen K}


def jetAt (P:Pen K) (x y:V→K) (p:V):Jet K:=
  ⟨P (x p),P (y p),P (P (x p)),P (P (y p))⟩

theorem travels (f:Diagram s t x y w) (P:Pen K):Travel t x w (jetAt P x y):=by
  constructor
  · intro e h
    refine ⟨P (w e).1,P (w e).2,P (P (w e).1),P (P (w e).2),?_⟩
    intro i
    simp only [jetAt]
    have a:=P.along (f e h i).2
    constructor
    · grind
    rw [a,P.add,P.add,P.mul,P.mul];grind
  intro e he i
  simp only [Bird.still,jetAt]
  rintro ⟨a,b⟩
  rw [a,b,P.zero];simp

def PinCost (s:List V) (t:List (Quad V)) (x:V→K) (w:Quad V→K×K) (B:Nat):=
  ∀J:V→Jet K,Travel t x w J→s.length≤B*count s (Bird.still J)→∀p∈s,Bird.still J p

theorem Window.propagate (g:Window S D s t x y w) (h:PinCost s t x w B)
    (a:P.quiet S) (m:s.length≤B*count s (vanishes D P x y)):
    ∀p∈s,vanishes D P x y p:=by
  let J:=jetAt (P.bracket D) x y
  have z (p:V) (mem:p∈s):Bird.still J p↔vanishes D P x y p:=by
    obtain ⟨i,j⟩:=g.own _ mem
    simp only [J,jetAt,Bird.still,vanishes,Pen.bracket,a i,a j,D.zero];grind
  have k:s.length≤B*count s (Bird.still J):=Nat.le_trans m (Nat.mul_le_mul_left _
      (count_mono s fun p mem=> (z p mem).mpr))
  exact fun p mem=>(z p mem).mp (h J (travels g.diagram _) k p mem)

theorem Window.lock (g:Window S D s t x y w) (h:PinCost s t x w B)
    (m:l.Sublist t) (side:∀e∈l,Side S D x w k e)
    (he:e∈l)
    (cm:s.length≤B*count s (shared l (pick k .A) (pick k .B) (pick k .C) e))
    (quiet:P.quiet S)
    (a:vanishes D P x y (pick k .A e)) (b:P (D (x (pick k .B e)))=0):
    ∀p∈s,vanishes D P x y p:=by
  have b':vanishes D P x y (pick k .B e):=by
    refine ⟨b,?_⟩
    rw [g.cross quiet (m.subset he) (side e he).1 a (spinRole k .B)]
    unfold pick at b
    rw [b];grind
  exact g.propagate h quiet (Nat.le_trans cm (Nat.mul_le_mul_left _
    (count_mono _ fun _ _=>g.common m side he quiet a b')))

def Ticket (s:List V) (D:Pen K) (S:K→Prop) (x y:V→K) (L:List K):=
  ∃l:List K,l.length≤3 ∧
    ∀P:Pen K,P.quiet (Gen S (L++l))→∀p∈s,P (D (x p))=0 ∧ P (D (y p))=0

theorem Window.ticket {L:List K} (g:Window (Gen S L) D s t x y w)
    (h:PinCost s t x w (bar (B*2))) (p:0<B)
    (gr:∀l:List (Quad V),l.Sublist t→∀k:Nat,Ready s l (pick k .A) (pick k .B) (pick k .C))
    (ss:s.Nodup) (den:s.length^2≤B*t.length) (sz:2*Moss.fee (12*(B*2))<s.length):
    Ticket s D S x y L:=by
  obtain ⟨k,l,m,bd,side⟩:=majority g.rank g.apart
  obtain ⟨e,he,cm⟩:=pin_pairs (gr _ m k) ss (Nat.mul_pos p (by decide))
    (Nat.le_trans den (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left B bd)) sz
  let j:=[D (x (pick k .A e)),D (y (pick k .A e)),D (x (pick k .B e))]
  refine ⟨j,by simp [j],?_⟩
  intro P q
  have quiet:P.quiet (Gen S L):=q.nest (Gen.down (.self _) (List.subset_append_left _ _))
  have f:∀x∈j,P x=0:=fun _ z=>q (Gen.has _ (List.mem_append_right _ z))
  exact g.lock h m side he cm quiet ⟨f _ (by simp [j]),f _ (by simp [j])⟩ (f _ (by simp [j]))

end
end Array101.Heron

#print axioms Array101.Heron.Window.ticket
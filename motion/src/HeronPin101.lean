import HeronPins101
namespace Array101.Heron
open Array101.Wave Array101.Bird
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.Band Array101.OrderCut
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


theorem carried_cost (u:A.p (fun n=>PinCost s t (X n) (W n) B)):
    PinCost s t (lift A X) (lift₂ A W) B:=by
  intro J m z i hi
  let j (n:Nat) (i:V):=unfoldJet A (J i) n
  have at_p (i:V):Bird.still J i↔A.p (fun n=>Bird.still (j n) i):=by
    have k:=active_iff (A:=A) (P:=unfoldJet A (J i))
    rw [fold_unfold] at k
    exact k
  have v:A.p (fun n=>∀i∈s,Bird.still J i→Bird.still (j n) i):=
    A.every s (fun n i=>Bird.still J i→Bird.still (j n) i) (by
      intro i _
      by_cases a:Bird.still J i
      · exact A.more ((at_p i).mp a) (fun _ g _=>g)
      exact A.more u (fun _ _ b=>False.elim (a b)))
  refine (at_p i).mpr (A.more (A.both u (A.both (travel_down m) v)) ?_)
  rintro n ⟨g,r,p⟩
  exact g _ r (Nat.le_trans z (Nat.mul_le_mul_left _ (count_mono _ p))) _ hi

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem presented {S:Cloud A K→Prop} {D:Pen (Cloud A K)} (b:Base S)
    (f:A.p (fun n=>Raw s t (X n) (Y n) (W n) R))
    (l:∀p∈s,S (lift A X p) ∧ S (lift A Y p))
    (r:∀e∈t,Secant S D (lift₂ A W) e):
    Window S D s t (lift A X) (lift A Y) (lift₂ A W):=by
  have q:A.p (fun n=>Diagram s t (X n) (Y n) (W n)):=A.more f (fun n g e m i=>
    ⟨designate g.gr _ _ m,g.sh e m _ (chosen i e)⟩)
  refine ⟨b,carried q,l,r,?_,?_⟩
  · intro e he i j d eq
    have c:=(agree_iff A (fun n=>X n (name i e)) (fun n=>X n (name j e))).mp eq
    obtain ⟨n,g,k⟩:=Ultra.exists_at (A.both f c)
    have z:=gap_apart g.gp he d;grind
  intro e he e' he' i u v d eq
  have c:=(agree_iff A (fun n=>(W n e).1) (fun n=>(W n e').1)).mp eq
  obtain ⟨n,g,k⟩:=Ultra.exists_at (A.both f c)
  exact d (Variation.equal_gradient g.gr g.sh he he' u v k)

theorem pin (law:Abel.NoCode V K) (cg:Cages V K) (barrier:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat): 
    ∃N:Nat,∀{s:List V} {t:List (Quad V)} {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {S:Cloud A K→Prop} {L:List (Cloud A K)} {D:Pen (Cloud A K)},
      N≤s.length→ s.length^2≤B*t.length→Wave.Strong s t d→
      A.p (fun n=>Raw s t (X n) (Y n) (W n) R)→
      (∀p∈s,lift A X p∈L ∧ lift A Y p∈L)→
      (∀e∈t,∃α β:Cloud A K,(α≠0∨β≠0) ∧
        ∀P:Pen (Cloud A K),P.quiet (Gen S L)→
          α*P (D (lift₂ A W e).1)+β*P (D (lift₂ A W e).2)=0)→
      ∃l:List (Cloud A K),l.length≤3 ∧
        ∀P:Pen (Cloud A K),P.quiet (Gen S (L++l))→
        ∀p∈s,P (D (lift A X p))=0 ∧ P (D (lift A Y p))=0:=by
  let k:=bar (B*2)
  have kp:0<k:=Nat.succ_pos _
  obtain ⟨N,u⟩:=Bird.motion law cg barrier cp R d k kp
  refine ⟨N+k,?_⟩
  intro s t A X Y W S L D sz den strong f own rank
  obtain ⟨q,g⟩:=Ultra.exists_at f
  have z:0<s.length:=by omega
  have b:=Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.pow_pos z) den)
  have m:=presented (D:=D) (Gen.base S L) f
    (fun i h=>⟨Gen.has _ (own _ h).1,Gen.has _ (own _ h).2⟩) rank
  have h:A.p (fun n=>PinCost s t (X n) (W n) k):=
    A.more f (fun _ a _=>u (by omega) a strong)
  exact m.ticket (carried_cost h) b (fun _ j=>seats (g.restrict j).gr) g.gr.nv den
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (show k≤s.length by omega))

end
end Array101.Heron

#print axioms Array101.Heron.pin
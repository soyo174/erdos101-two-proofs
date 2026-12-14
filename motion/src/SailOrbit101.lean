import SailPatch101
namespace Array101.Sail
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

open Array101.Abel.Palette
variable {F:Abel.Palette.Task K}
def Through (F:Abel.Palette.Task K) (k:Nat) (t:List (Quad V)) (x:V→K) :=
  ∀e∈t,Focus F (x (pick k .A e)) (x (pick k .B e)) (x (pick k .C e)) (x (pick k .D e))

def focusFee (d:Nat):=4*(Abel.Palette.threshold (8*d)*Abel.Palette.threshold (8*d))

omit [OrderedRing K] in
theorem concentrate (g:Ready s t (pick k .A) (pick k .B) (pick k .C))
    (pos:0<t.length) (dp:0<d) (den:s.length^2≤d*t.length) (z:Curved F)
    (q:Through F k t x) :
    ∃l:List (Quad V), l.Sublist t ∧ t.length≤focusFee d*l.length ∧
      FixedPair (spinRole k .A) (spinRole k .B) l x := by
  let tag:Quad V→Triple K:=fun e=>⟨x (pick k .A e),x (pick k .B e),x (pick k .C e)⟩
  let T:=vals t tag
  have pts (i:Triple K) (m:i∈T):level F i ∧
      i.u∈vals s x ∧ i.v∈vals s x ∧ i.z∈vals s x:=by
    obtain ⟨e,he,rfl⟩:=val_in.mp m
    exact ⟨⟨_,q _ he⟩,val_at (g.ka _ he),val_at (g.kb _ he),val_at (g.kc _ he)⟩
  have images (i) (hi:i∈cross T Triple.z) : Abel.Palette.chart F i := by
    obtain ⟨r,eq,ne⟩:=select_in hi
    obtain ⟨a,b⟩:=Abel.mem_box.mp r
    exact ⟨(pts _ a).1,(pts _ b).1,eq,ne⟩
  have ab:Simple (vals s x) T Triple.u Triple.v:=
    ⟨fun _ h=>⟨(pts _ h).2.1,(pts _ h).2.2.1⟩,fun _ i _ j=>z.ab _ _ (pts _ i).1 (pts _ j).1⟩
  have web:Web T Triple.u Triple.v Triple.z:=
    ⟨fun _ i _ j=>z.rise _ _ (images _ i) (images _ j),
      fun _ i _ j _ p _ r=>z.fix _ _ _ _ (images _ i) (images _ j) (images _ p) (images _ r)⟩
  have ca:Simple s t (pick k .C) (pick k .A):=
    ⟨fun _ i=>⟨g.kc _ i,g.ka _ i⟩,fun _ i _ j h y=>g.ac _ i _ j y h⟩
  obtain ⟨e,_,cut⟩:=atom x tag
    ⟨fun _ i=>⟨g.ka _ i,g.kb _ i⟩,g.ab⟩
    ⟨fun _ i=>⟨g.kb _ i,g.kc _ i⟩,g.bc⟩ ca g.nd pos
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) ab
    ⟨fun _ i=>⟨(pts _ i).2.2.1,(pts _ i).2.2.2⟩,fun _ i _ j=>z.bc _ _ (pts _ i).1 (pts _ j).1⟩
    ⟨fun _ i=>⟨(pts _ i).2.2.2,(pts _ i).2.1⟩,fun _ i _ j=>z.ca _ _ (pts _ i).1 (pts _ j).1⟩
    (web.sparse ab (Abel.clean _) (show 0<8*d by omega)) (by rwa [←Nat.pow_two]) dp
  refine ⟨block t tag (tag e),List.filter_sublist,Nat.le_of_lt cut,?_⟩
  intro i hi j hj
  have u:tag i=tag j:=(select_in hi).2.trans (select_in hj).2.symm
  exact ⟨congrArg Triple.u u,congrArg Triple.v u⟩

theorem no_curve (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (dp:0<d) (R:K) (k:Nat) : ∃N:Nat,∀{A:Ultra} {t:List (Quad V)} {x:V→K}
    {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {F:Abel.Palette.Task K},
    N<t.length → Tide A R d t x X Y W → Curved F → ¬Through F k t x := by
  obtain ⟨m,δ,pos,low⟩:=Band.separated law bar cp (spin_ne k (by simp :Role.A≠.B)) R (d*focusFee d)
  refine ⟨m^2,?_⟩
  intro A t x X Y W F hi p z q
  obtain ⟨n,a,s,r,u,b⟩:=p.show_at (Nat.le_of_lt hi) (p.cluster pos k)
  obtain ⟨l,v,sz,y⟩:=concentrate (seats r.gr k) (by omega) dp u z q
  have pay:s.length^2 ≤ d*focusFee d*l.length:=by
    rw [Nat.mul_assoc];exact Nat.le_trans u (Nat.mul_le_mul_left _ sz)
  refine low b pay (r.restrict v) ?_
  intro e i f j
  have u:=a _ (v.subset i) _ (v.subset j)
  exact ⟨u _ (by simp) (y _ i _ j).1,u _ (by simp) (y _ i _ j).2⟩

end
end Array101.Sail
#print axioms Array101.Sail.no_curve
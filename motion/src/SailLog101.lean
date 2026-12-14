import SailLed101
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

variable {G:Type} [IntModule G]
structure Log (t:List (Quad V)) (x:V→K) (k:Nat) (f g h:V→G) : Prop where
  sum : ∀e∈t,f (pick k .A e)+g (pick k .B e)=h (pick k .C e)
  one : ∀e∈t,∀u∈t,f (pick k .A e)=f (pick k .A u) ↔ x (pick k .A e)=x (pick k .A u)
  two : ∀e∈t,∀u∈t,g (pick k .B e)=g (pick k .B u) ↔ x (pick k .B e)=x (pick k .B u)
  three : ∀e∈t,∀u∈t,h (pick k .C e)=h (pick k .C u) ↔ x (pick k .C e)=x (pick k .C u)

variable {f g h:V→G}
section
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Log.cut (z:Log t x k f g h) (v:l.Sublist t) : Log l x k f g h :=
  ⟨fun _ e=>z.sum _ (v.subset e),fun _ e _ u=>z.one _ (v.subset e) _ (v.subset u),
    fun _ e _ u=>z.two _ (v.subset e) _ (v.subset u),
    fun _ e _ u=>z.three _ (v.subset e) _ (v.subset u)⟩

theorem Log.latin (z:Log t x k f g h) :
    Latin t (pick k .A) (pick k .B) (pick k .C) x := by
  constructor
  all_goals
    intro e i u j
    have := z.sum _ i
    have := z.sum _ j
    have := z.one _ i _ j
    have := z.two _ i _ j
    have := z.three _ i _ j
    grind

theorem Log.halt (z:Log t x k f g h)
    (y:reads t (pick k .A) (pick k .C) (pick k .D) x)
    (sub:l.Sublist t) {L:Nat→Nat} {M:Nat}
    (q:∀e∈l,∀u∈l, Abel.Chase.Close (t.map (roll k)) L M (roll k e) (roll k u)) :
    FixedPair (spinRole k .A) (spinRole k .B) l x := by
  have aa (e:Quad V):(roll k e).a=pick k .A e:=(spin_label e .A k).symm
  have bb (e:Quad V):(roll k e).b=pick k .B e:=(spin_label e .B k).symm
  have cc (e:Quad V):(roll k e).c=pick k .C e:=(spin_label e .C k).symm
  have dd (e:Quad V):(roll k e).d=pick k .D e:=(spin_label e .D k).symm
  have h1:∀e∈t.map (roll k),f e.a+g e.b=h e.c:=by
    intro u hu
    obtain ⟨e,i,rfl⟩:=List.mem_map.mp hu
    rw [aa,bb,cc]
    exact z.sum _ i
  have h2:∀e∈t.map (roll k),∀u∈t.map (roll k),e.d=u.d→h e.c=h u.c→f e.a=f u.a:=by
    intro p hp q hq
    obtain ⟨e,i,rfl⟩:=List.mem_map.mp hp
    obtain ⟨u,j,rfl⟩:=List.mem_map.mp hq
    rw [dd,dd,cc,cc,aa,aa]
    exact fun r a=>(z.one _ i _ j).mpr (y _ i _ j r ((z.three _ i _ j).mp a))
  intro e i u j
  obtain ⟨a,b,_⟩:=(q _ i _ j).exactly h1 h2
  rw [aa,aa] at a
  rw [bb,bb] at b
  exact ⟨(z.one _ (sub.subset i) _ (sub.subset j)).mp a,
    (z.two _ (sub.subset i) _ (sub.subset j)).mp b⟩
end

theorem Tide.cluster (z:Tide A R d t x X Y W) (ep:0<δ) (k:Nat) :
    A.p (fun n=>∀e∈t,∀u∈t,∀i∈[spinRole k .A,spinRole k .B],
       x (name i e)=x (name i u)→Box δ (X n (name i e)-X n (name i u))) := by
  refine every t _ (fun e i=>every t _ (fun u j=>every _ _ ?_))
  intro v _
  have q:=(z.axis e i v).sub (z.axis u j v) _ ep
  exact A.more q (fun _ h y=>by unfold Box at *;grind)

theorem no_read (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (dp:0<d) (R:K) (k:Nat) : ∃N:Nat,∀{A:Ultra} {t:List (Quad V)} {x:V→K}
    {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {G:Type} [IntModule G] {f g h:V→G},
    N<t.length → Tide A R d t x X Y W → Log t x k f g h →
    ¬reads t (pick k .A) (pick k .C) (pick k .D) x := by
  obtain ⟨B,big⟩:=Sundial.arch cp R
  obtain ⟨J,P,_,_,job⟩:=coil law bar cp d (B+1) k dp (Nat.succ_pos _)
  obtain ⟨M,act⟩:=job (fun _=>0)
  obtain ⟨m,δ,pos,low⟩:=Band.separated law bar cp (spin_ne k (by simp :Role.A≠.B)) R P
  refine ⟨(m+J)^2,?_⟩
  intro A t x X Y W G inst f g h hi z r read
  obtain ⟨n,o,s,u,v,b⟩:=z.show_at (Nat.le_of_lt hi) (z.cluster pos k)
  have bound:∀j∈s,Box ((B+1:Nat):K) (X n j):=by
    intro j hj
    have:=u.bx _ hj
    rw [Semiring.natCast_succ]
    unfold Box at *
    grind
  rw [Nat.pow_two] at v
  obtain ⟨L,cut,size,q⟩:=act (by omega :J≤s.length) v u.gr u.th u.sh u.gp bound
  have w:=r.halt read cut q
  refine low (by omega:m≤s.length) size (u.restrict cut) ?_
  intro e i a j
  have p:=o _ (cut.subset i) _ (cut.subset j)
  exact ⟨p _ (by simp) (w _ i _ j).1,p _ (by simp) (w _ i _ j).2⟩

end
end Array101.Sail
#print axioms Array101.Sail.Log.halt
#print axioms Array101.Sail.no_read
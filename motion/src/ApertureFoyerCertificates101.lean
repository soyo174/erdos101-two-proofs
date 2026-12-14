import ApertureFoyerColumn101
/- Extract simultaneous fixed-chart Full and dimension certificates from the sequence-level span tests. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

def Admits (s:List V) (M:V→Fin m→K) (z:V→K) (d:K):Prop:=
  ∃a:Fin m→K,∀i∈s,Box d (z i-dot (M i) a)

def Opens (s:List V) (M:V→Fin m→K) (X Y:V→K) (r:Mode V K) (d:K):Prop:=
  ∃a b c:Fin m→K,∀i∈s,
    Box d (r.u i-(dot (M i) a+X i*dot (M i) c)) ∧
    Box d (r.v i-(dot (M i) b+Y i*dot (M i) c))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Opens.rep (w:Opens s M X Y r δ) (v:∀j,Scalar t X (fun i=>M i j)):
    ∃h Z,Rep t X X Y h Z ∧ Size s (reset r h 1) δ:=by
  have f (a:Fin m→K):Scalar t X (fun i=>dot (M i) a):=
    of_dot (Array101.Harp.scalar t X) ⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩ v a
  obtain ⟨a,b,c,l⟩:=w
  let u:=fun i=>dot (M i) a+X i*dot (M i) c
  let y:=fun i=>dot (M i) b+Y i*dot (M i) c
  refine ⟨⟨u,y⟩,_,⟨f c,?_,?_⟩,?_⟩
  · change Scalar t X (fun i=>u i-X i*dot (M i) c)
    rw [show (fun i=>u i-X i*dot (M i) c)=(fun i=>dot (M i) a) by funext i;unfold u;grind]
    exact f a
  · change Scalar t X (fun i=>y i-Y i*dot (M i) c)
    rw [show (fun i=>y i-Y i*dot (M i) c)=(fun i=>dot (M i) b) by funext i;unfold y;grind]
    exact f b
  intro i j
  simp only [reset,Semiring.one_mul]
  exact l _ j

theorem gather {P Q:Nat→I→Prop} (A:Ultra) (z:I)
    (h:∀u:Nat→I,A.p (fun n=>P n (u n))→A.p (fun n=>Q n (u n))):
    A.p (fun n=>∀i,P n i→Q n i):=by
  rcases A.side (fun n=>∀i,P n i→Q n i) with y|no
  · exact y
  have v (n:Nat):∃i,(¬∀i,P n i→Q n i)→P n i ∧ ¬Q n i:=by
    by_cases b:∀i,P n i→Q n i
    · exact ⟨z,fun k=>(k b).elim⟩
    obtain ⟨i,j⟩:=Classical.not_forall.mp b
    exact ⟨i,fun _=>⟨Classical.byContradiction (fun u=>j (fun k=>(u k).elim)),
      fun e=>j (fun _=>e)⟩⟩
  obtain ⟨r,u⟩:=Classical.axiomOfChoice v
  have l:=h r (A.more no (fun n q=>(u n q).1))
  obtain ⟨n,q,w⟩:=Ultra.exists_at (A.both no l)
  exact ((u n q).2 w).elim

theorem certify (cp:Supremum K)
    (g:A.p (fun n=>Ridge.Hull.Chart (ss n) (tt n) (XX n) (YY n) (WW n)))
    (p:A.p (fun n=>∀j,Scalar (tt n) (XX n) (fun i=>MM n i j)))
    (col:∀z:Nat→V→K,
      A.p (fun n=>Scalar (tt n) (XX n) (z n) ∧ ∀i∈ss n,Box 2 (z n i))→
      A.p (fun n=>Admits (ss n) (MM n) (z n) 1))
    (vel:∀r:Nat→Mode V K,
      A.p (fun n=>Fits (tt n) (XX n) (WW n) (r n) ∧ Size (ss n) (r n) 2)→
      A.p (fun n=>Opens (ss n) (MM n) (XX n) (YY n) (r n) 1)):
    A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)≤m):=by
  have l:=gather (P:=fun n f=>Scalar (tt n) (XX n) f ∧ ∀i∈ss n,Box 2 (f i))
    (Q:=fun n f=>Admits (ss n) (MM n) f 1) A (fun _=>0) col
  have k:=gather (P:=fun n r=>Fits (tt n) (XX n) (WW n) r ∧ Size (ss n) r 2)
    (Q:=fun n r=>Opens (ss n) (MM n) (XX n) (YY n) r 1)
    A ⟨fun _=>0,fun _=>0⟩ vel
  apply A.more (A.both (A.both g p) (A.both l k))
  rintro n ⟨⟨u,v⟩,x,y⟩
  constructor
  · apply Classical.byContradiction
    intro bad
    obtain ⟨r,f,s,w⟩:=witness cp u bad
    obtain ⟨h,z,j,q⟩:=(y _ ⟨f,s⟩).rep v
    exact w _ _ j q
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨f,a,b,w⟩:=extra cp u.1 v lt
  obtain ⟨c,t⟩:=x _ ⟨a,b⟩
  exact w c t

end Foyer
end
end Aperture101.Motion

import ApertureOrbitBands101
/- Uniform exclusion of every projectively normalized polynomial law along the two actual directions. -/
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

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

def forecast_error (x:V→K) (k:Nat) (δ:K) (M:Nat→Quad V→K) (e:Quad V):=
  fitting k δ (fun i=>M i e) (ratio dots x e)

theorem anti_row (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0<R) (D Q k d:Nat) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {M:Nat→Quad V→K},
      Spray A R H D I t x y w X Y W → N<t.length → v.Sublist t →
      (∀i<k,Rowwise v Quad.a w d (M i)) → (∀i<k,Rowwise v Quad.b w d (M i)) →
      (∀e∈v,forecast_error x k δ M e) → Q*v.length<t.length:=by
  obtain ⟨N,δ,p,z⟩:=forecast cg bar cp R rp D ((k+1)*Q) k (allowance d) d₀
    (Nat.mul_pos (by omega) q)
  refine ⟨N,δ,p,?_⟩
  intro A I H t v x y w X Y W M g n s a b h
  let P:=fun j e=>e∈v ∧ Leading k (fun i=>M i e) j
  apply gather (k:=k) (P₀:=P) (by omega) s g.sample.nd
  · intro e i
    obtain ⟨j,o,r,_⟩:=h e i
    obtain ⟨l,u⟩:=headroom (u₀:=fun j=>M j e) (k:=k) ⟨j,o,r⟩
    exact ⟨l,u.1,i,u⟩
  intro j m
  let E:=part t (P j)
  have e:E.Sublist t:=List.filter_sublist
  have info (u:Quad V) (a:u∈E) : P j u :=(mem.mp a).2
  have v₀ : E⊆v:=fun _ s=>(info _ s).1
  have nz:∀f∈E,M j f≠0:=fun _ s=>(info _ s).2.2.1
  apply Nat.le_of_lt
  apply z (M:=fun i f=>M i f/M j f) g n e
  · exact ⟨normalize_cuts cp m (fun _ h=>(a _ h).restrict v₀) nz,
      normalize_cuts cp m (fun _ h=>(b _ h).restrict v₀) nz⟩
  exact fun _ i=>⟨norm_row (info _ i).2,leading_fit (info _ i).2 (h _ (v₀ i)) p⟩

inductive ScreenPoly (K:Type) [Field K] (d:Nat) : (K→K→K)→Prop
  | zero : ScreenPoly K d (fun _ _=>0)
  | mono (a:K) (i j:Nat): i+j<d → ScreenPoly K d (fun x y=>a*x^i*y^j)
  | sub {p q:K→K→K}:ScreenPoly K d p → ScreenPoly K d q →
      ScreenPoly K d (fun x y=>p x y-q x y)

variable {P₂:K→K→K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ScreenPoly.line (g:ScreenPoly K d P₂) (a b:K):
    RayPoly (d+d) (fun z=>P₂ z (b-z*a)):=by
  let B: (Unit→K)→Prop:=fun _=>True
  have s:RingOf B:=⟨trivial,trivial,fun _ _=>trivial,fun _ _=>trivial⟩
  have first:Degree B 2 (fun _ z=>b-z*a):=by
    have va:Degree B 2 (fun _ z=>z*a):=by
      rw [show (fun (_:Unit) (z:K)=>z*a)=(fun _ z=>a*z) by funext;grind]
      exact (Degree.variableZ s).scale s trivial
    exact ((Degree.const (r:=fun _=>b) (show B _ from trivial)).more (by decide)).sub va
  have powers (j:Nat):Degree B (1+2*j) (fun _ z=>(b-z*a)^j):=by
    induction j with
    | zero=>simp only [Semiring.pow_zero];exact Degree.const trivial
    | succ j ih=>
      rw [show (fun (_:Unit) (z:K)=>(b-z*a)^(j+1))=(fun _ z=>(b-z*a)^j*(b-z*a))
        by funext;rw [Semiring.pow_succ]]
      exact (ih.mul first s).more (by omega)
  induction g with
  | zero=>exact ⟨fun _=>0,fun z=>(stripe_zero (by simp) z).symm⟩
  | mono c i j p=>
    have m:=((powers j).scale s (r:=fun _=>c) trivial).shift i
    have e:=from_degree (m.more (show 1+2*j+i≤d+d by omega)) ()
    rw [show (fun z:K=> (fun x y=>c*x^i*y^j) z (b-z*a))=
      (fun z=>c*(b-z*a)^j*z^i) by funext;grind]
    exact e
  | sub _ _ p q=>exact p.sub q

def readout (w:Quad V→K×K) (G:Nat→K→K→K) (i:Nat) (e:Quad V) :=
  G i (w e).1 (w e).2

theorem along (s:Spray A R H D I t x y w X Y W)
    (h:∀e,Hit dots e (q e)) (g:ScreenPoly K d P₂) :
    Rowwise t q w (d+d) (fun e=>P₂ (w e).1 (w e).2):=by
  refine ⟨fun i a=>P₂ a (y i-a*x i),fun i=>g.line _ _,?_⟩
  intro e i
  have m:=s.rows e i _ (h e)
  unfold On at m
  simp only [show y (q e)-(w e).1*x (q e)=(w e).2 by grind]

theorem anti_locus (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0<R) (D Q k d:Nat) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀ {A:Ultra} {I:Nat} {H:Signal K}
      {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {G:Nat→K→K→K},
      Spray A R H D I t x y w X Y W → N<t.length →
      (∀i<k,ScreenPoly K d (G i)) →
      Q*count t (forecast_error x k δ (readout w G))<t.length:=by
  obtain ⟨N,δ,u,a⟩:=anti_row cg bar cp R rp D Q k (d+d) d₀ q
  refine ⟨N,δ,u,?_⟩
  intro A I H t x y w X Y W G s n g
  let v:=part t (forecast_error x k δ (readout w G))
  have h:v.Sublist t:=List.filter_sublist
  exact a (M:=readout w G) s n h
    (fun i b=>(along s (fun _=>.inl rfl) (g i b)).restrict h.subset)
    (fun i b=>(along s (fun _=>.inr (.inl rfl)) (g i b)).restrict h.subset)
    (fun _ b=>(mem.mp b).2)

end
end Aperture101.Glint

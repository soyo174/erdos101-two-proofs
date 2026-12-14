import ApertureSpout101
/- A nonnegligible common projective velocity, including arbitrary algebraic branches on three chosen roles. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

variable {C:Nat→Sheet V K}
variable {p' q' a₀ b₀ c₀ d₁ i₀ j₀:Cloud A K}

theorem mint_match (g:∀n,Mint cp D k m n R (C n) (E n)) {i:Role}
    (h:conform p' q' a₀ b₀ c₀ d₁ i₀ j₀ (freeze A (mint_board C) E k i)
       (gradient A (mint_board C) E*freeze A (mint_board C) E k i+intercept A (mint_board C) E)
       (edge₁ A C E k i) (edge₂ A C E k i)):
    A.p (fun n=>let z:=pick k i (E n);conform (rep A p' n) (rep A q' n)
       (rep A a₀ n) (rep A b₀ n) (rep A c₀ n) (rep A d₁ n) (rep A i₀ n) (rep A j₀ n)
       ((C n).x z) ((C n).y z) ((C n).u z) ((C n).v z)):=by
  let z n:=pick k i (E n)
  let u n:=(C n).x (z n)
  let v n:=(C n).y (z n)
  have j:mk A v=gradient A (mint_board C) E*freeze A (mint_board C) E k i+intercept A (mint_board C) E:=
    (agree_iff A v (fun n=>((C n).w (E n)).1*u n+((C n).w (E n)).2)).mpr (A.all (fun n=>(g n).place i))
  rw [←j] at h
  have l:mk A (fun n=>(C n).u (z n))=mk A (fun n=>xfield (rep A p' n) (rep A a₀ n)
      (rep A b₀ n) (rep A i₀ n) (rep A j₀ n) (u n) (v n)):=by
    change edge₁ A C E k i=xfield (mk A (rep A p')) (mk A (rep A a₀)) (mk A (rep A b₀))
      (mk A (rep A i₀)) (mk A (rep A j₀)) (mk A u) (mk A v)
    rw [rep_eq,rep_eq,rep_eq,rep_eq,rep_eq];exact h.1
  have r:mk A (fun n=>(C n).v (z n))=mk A (fun n=>yfield (rep A q' n) (rep A c₀ n)
      (rep A d₁ n) (rep A i₀ n) (rep A j₀ n) (u n) (v n)):=by
    change edge₂ A C E k i=yfield (mk A (rep A q')) (mk A (rep A c₀)) (mk A (rep A d₁))
      (mk A (rep A i₀)) (mk A (rep A j₀)) (mk A u) (mk A v)
    rw [rep_eq,rep_eq,rep_eq,rep_eq,rep_eq];exact h.2
  exact A.both ((agree_iff A _ _).mp l) ((agree_iff A _ _).mp r)

theorem mint_false (A:Ultra) (g:∀n,Mint cp D k m n R (C n) (E n)):False:=by
  obtain ⟨p,q,a,b,c,d,i,j,o,u,v,w⟩:=projected_triple ((characteristic K).cloud A)
    (records_base A cp (mint_book C m)) (mint_air A g)
    (mint_travel A g (i:=.A) (by intro e;cases e))
    (mint_travel A g (i:=.B) (by intro e;cases e))
    (mint_travel A g (i:=.C) (by intro e;cases e))
    (mint_flex A g (i:=.A) (by intro e;cases e))
    (mint_flex A g (i:=.B) (by intro e;cases e))
    (mint_flex A g (i:=.C) (by intro e;cases e))
  unfold Equip at o
  simp at o
  obtain ⟨p₀,q₀,a₀,b₀,c₀,d₀,i₀,j₀⟩:=o
  obtain ⟨n,P,Q,B,H,C,D,I,J,U,V,W⟩:=Ultra.exists_at (A.both (recorded_root p₀)
    (A.both (recorded_root q₀) (A.both (recorded_root a₀) (A.both (recorded_root b₀)
    (A.both (recorded_root c₀) (A.both (recorded_root d₀) (A.both (recorded_root i₀)
    (A.both (recorded_root j₀) (A.both (mint_match g u) (A.both (mint_match g v) (mint_match g w)))))))))))
  apply (g n).fend _ P _ Q _ B _ H _ C _ D _ I _ J
  intro l h
  cases l with
  | A=>exact U
  | B=>exact V
  | C=>exact W
  | D=>exact (h rfl).elim

theorem algebraic_motion (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D k m:Nat) :
    ∃N Q:Nat,0<N ∧ 0<Q ∧
    ∀{s:List V} {t:List (Quad V)} {x y u v:V→K} {w:Quad V→K×K}
      {c d:Quad V→K} {f g:Role→ChartCoef K}, Raw s t x y w R → N≤s.length →
      s.length^2 ≤ D*t.length → complies t k x u v w c d → cuts3 m f k t x y u →
      cuts3 m g k t x y v → ∃p q a b c' d' i j:K,t.length≤Q*count t
        (behaves k x y u v p q a b c' d' i j):=by
  apply Classical.byContradiction
  intro p
  have h:Unstamped V R D k m:=by
    intro N Q
    apply Classical.byContradiction
    intro e
    apply p
    refine ⟨N+1,Q+1,by omega,by omega,?_⟩
    intro s t x y u v w c d f g raw len cost star cut₁ cut₂
    apply Classical.byContradiction
    intro no
    exact e ⟨⟨s,t,x,y,u,v,w,c,d,f,g⟩,⟨raw,cost,cut₁,cut₂,star⟩,Nat.le_of_succ_le len,
      fun p q a b c d i j=>Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ Q))
        (Nat.lt_of_not_ge (fun y=>no ⟨p,q,a,b,c,d,i,j,y⟩))⟩
  let z:=print_sheet law cg bar cp h
  exact mint_false (C:=fun n=>choose (z n)) (E:=fun n=>choose (choose_spec (z n)))
    Germ.free (fun n=>choose_spec (choose_spec (z n)))

end
end Aperture101.Motion

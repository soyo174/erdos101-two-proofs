import ApertureDawn101
/- First-velocity growth belongs to the original strong parent, including on a dense core of its rows. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Harbor
open Census Pendulum Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A B:Ultra} {J:Deck V} {R:K}
  {F:Table K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h D:Nat} {L:Role→List (Nat→V→K)}

open Array101.Pipit (Calm Ceiling)
open Array101.Wave (Strong)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
namespace Fleet
variable (C:Fleet J R)

def original (d:Nat):Prop:=∀n,∃E:List (Quad V),(J.t n).Sublist E ∧
  Raw (J.s n) E (C.x n) (C.y n) (C.w n) R ∧ Strong (J.s n) E d ∧
  ¬Mast.display (J.s n) (C.x n) (C.y n) (fun p=>C.speed n (C.x n p)) (fun p=>C.speed n (C.y n p))

def derive (n:Nat):Diff (All K):=
  ⟨(C.speed n).fn,fun _=>trivial,fun _ _=>(C.speed n).sub _ _,fun _ _=>(C.speed n).mul _ _⟩

theorem high (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d) (w:J.Thick A) (i:Role):
    Rise (C.rate A) (fiber A J.board) (C.x₀ A i) (C.y₀ A i) 1:=by
  intro p
  let u:=fun n=>C.speed (J.board n) (values (J:=J) C.x i n)
  let v:=fun n=>C.speed (J.board n) (values (J:=J) C.y i n)
  obtain ⟨a,f,h⟩:=fault_of_dep (A:=A) (τ:=J.board) (g:=values (J:=J) C.x i)
    (h:=values (J:=J) C.y i) (v:=u) p.1
  obtain ⟨b,g,k⟩:=fault_of_dep (A:=A) (τ:=J.board) (g:=values (J:=J) C.x i)
    (h:=values (J:=J) C.y i) (v:=v) p.2
  let m:=a+b
  obtain ⟨f₀,f₁⟩:=enlarge (n:=m) h (Nat.le_add_right _ _)
  obtain ⟨g₀,g₁⟩:=enlarge (n:=m) k (Nat.le_add_left _ _)
  let test:=fun n=>oneCut (C.derive n) m i (C.x n) (C.y n) (f₀ n) (g₀ n)
  let U:=fun n e=>Census.Active m 3 (f₀ n) ∧ Census.Active m 3 (g₀ n) ∧ test n e
  apply Run.reject w (P:=U) (A.more (A.both f₁ g₁) (fun _ h=>⟨h.1.1,h.2.1,h.1.2,h.2.2⟩))
  intro B
  obtain ⟨N,_,l⟩:=Mast.role law cg bar cp rp dp (Nat.succ_pos B) m i
  refine ⟨N,?_⟩
  intro n a e _ u
  obtain ⟨E,s,r,j,np⟩:=parent n
  have y:count (J.t n) (U n)≤count E (test n):=
    Nat.le_trans (count_mono _ (fun _ _ h=>h.2.2)) (List.Sublist.length_le (s.filter _))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ B) y)
    (l (D₀:=C.derive n) a r j Census.total (fun _ _=>⟨trivial,trivial⟩) np (f₀ n) (g₀ n) u.1 u.2.1)

theorem calm (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d)
    (w:Best J (book J (C.logbook n)) F A) (nn:1≤n) {f:Nat→Nat→ChartCoef K}
    (h:∀n,∀e∈J.t n,Fog m (C.x n) (C.w n) (C.speed n) (f n) e):
    Calm (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) n (C.line A) (C.intercept A):=by
  refine ⟨⟨(characteristic K).cloud A,ground _ _,C.relay (characteristic K) w,
    C.rise_line w.ok,C.apart w.ok,C.positions law cg bar cp w.ok,C.fixed_base A⟩,nn,
    C.high law cg bar cp rp dp parent w.ok,C.five_all law cg bar cp w.ok,
    C.obstruct w.ok h (characteristic K)⟩


theorem anchor (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d)
    (w:Best J (book J (C.logbook n)) F A) (nn:2*(k+1)≤n) {f:Nat→Nat→ChartCoef K}
    (h:∀n,∀e∈J.t n,Fog m (C.x n) (C.w n) (C.speed n) (f n) e) {L M:List (Cloud A K)}
    (p:carrier (C.rate A) (fiber A J.board) L M)
    (l:L.length<k) (u:M.length≤3)
    (points:∀i,C.x₀ A i∈L ∧ C.y₀ A i∈L):∃d m D:Nat,Array101.Meadow.Carrier V R d m D:=by
  have c:=C.calm law cg bar cp rp dp parent w (by omega) h
  rcases c.arrangement nn with free|⟨j,b,z⟩
  · have pair:=C.whistle (characteristic K) w .B .A (by intro g;cases g)
    have q:=four_cost c.ch c.base c.stable p (points .A).1 (points .A).2
      (points .B).1 (points .B).2 (free .A) (free .B) (by
        intro P e
        obtain ⟨Q,q,r,s⟩:=pair P e
        exact ⟨Q,q,fun _ j=>r _ (Array101.Pipit.inside (by omega) _ _ _ j),
          fun _ j=>s _ (Array101.Pipit.inside (by omega) _ _ _ j)⟩)
    have := Nat.mul_le_mul_left (k+1) u
    omega
  exact C.recover w c z (by omega) (characteristic K)
end Fleet
end Harbor
end
end Aperture101.Motion

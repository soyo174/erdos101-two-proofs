import ApertureForge101
/- Short physical coefficient packets exclude the all-double branch and yield a carrier. -/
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

variable {X' Y':Nat→V→K} {W':Nat→Quad V→K×K} {G₀:Nat→ChartCoef K} {e':Quad V}
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transport (a:A.p (fun n=>Pendulum.Chart m (X' n) (Y' n) (W' n)
      (C.speed (J.board n)) (G₀ (J.board n)) e')):
    Binds m (fun i=>Germ.mk A (fun n=>G₀ (J.board n) i))
      (C.rate A (lift₂ A W' e').1) (C.rate A (lift₂ A W' e').2)
      (row5 0 (Germ.lift A X') (lift₂ A W') e'):=by
  exact Pendulum.carried (τ:=J.board) (f:=G₀)
    (x:=fun n=>C.speed (J.board n) (W' n e').1)
    (y:=fun n=>C.speed (J.board n) (W' n e').2)
    (L:=[fun n=>X' n e'.c,fun n=>X' n e'.b,fun n=>X' n e'.a,
      fun n=>(W' n e').1,fun n=>(W' n e').2]) a


theorem cease (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (r:Nat):
    ∃N:Nat,∀M m d:Nat,∀{J:Deck V},∀C:Fleet J R,∀f':Nat→Nat→ChartCoef K,0<d→C.original d→
      (∀n,∀e∈J.t n,Fog m (C.x n) (C.w n) (C.speed n) (f' n) e)→
      (∀n,∀e∈J.t n,Packet R m r N M (C.x n) (C.y n) (C.w n) (C.speed n) (f' n 0) e)→
      ∃d m D:Nat,Array101.Meadow.Carrier V R d m D:=by
  obtain ⟨N,pin⟩:=Array101.Heron.pin law cg bar cp R r (2*r)
  refine ⟨N,?_⟩
  intro M m d J C f' dp parent fog packets
  let f:=fun n=>f' n 0
  obtain ⟨A,Z,best⟩:=attain J (book J (C.logbook (2*(2*M+1+1))))
  have g:A.p (fun n=>Packet R m r N M (C.x (J.board n)) (C.y (J.board n))
        (C.w (J.board n)) (C.speed (J.board n)) (f (J.board n)) (J.row n)):=
    A.more best.ok.rows (fun _ e=>packets _ _ e)
  obtain ⟨s,t,e,he,v,r,n,p,u,a⟩:=freeze_packet
    (X':=C.x∘J.board) (Y':=C.y∘J.board) (W':=C.w∘J.board) (G:=C.speed∘J.board)
    (F:=f∘J.board) (E:=J.row) g
  let X (n:Nat):=C.x (J.board n) ∘ u n
  let Y (n:Nat):=C.y (J.board n) ∘ u n
  let W (n:Nat):=C.w (J.board n) ∘ rowMap (u n)
  let L:=s.map (Germ.lift A X)++s.map (Germ.lift A Y)
  let S:=fiber (K:=K) A J.board
  let D:=C.rate A
  have ar:A.p (fun n=>Raw s t (X n) (Y n) (W n) R):=A.more a (fun _ b=>b.2.1)
  have own:∀i∈s,Germ.lift A X i∈L ∧ Germ.lift A Y i∈L:=fun i m=>
    ⟨List.mem_append_left _ (List.mem_map_of_mem m),
      List.mem_append_right _ (List.mem_map_of_mem m)⟩
  have rel:∀i∈t,row_rank (Gen S L) (D (lift₂ A W i).1) (D (lift₂ A W i).2):=by
    intro i j
    have y:=C.transport (A:=A) (m:=m) (X':=X) (Y':=Y) (W':=W) (G₀:=f) (e':=i)
      (A.more a (fun _ b=>b.2.2 i j))
    have ch:Unramified (Cloud A K):=(characteristic K).cloud A
    have av:=row_inside ar (Gen.base S L)
      (fun _ h=>⟨Gen.has _ (own _ h).1,Gen.has _ (own _ h).2⟩) j
    exact tight ch (Gen.base _ _) (y.no_pair ch (Gen.base S L)
      (fun d=>Gen.sub _ _ ⟨fun n=>f n d,rfl⟩) av)
  obtain ⟨l,c,q⟩:=pin (S:=S) (D:=D) n r v ar own rel
  have z:carrier D S L l:=by
    intro P m a b
    rcases List.mem_append.mp b with b|b
    · obtain ⟨i,j,rfl⟩:=List.mem_map.mp b
      exact (q P m i j).1
    obtain ⟨i,j,rfl⟩:=List.mem_map.mp b
    exact (q P m i j).2
  apply C.anchor law cg bar cp rp dp parent best (k:=2*M+1) (Nat.le_refl _) fog z (by simp [L];omega) c
  intro i
  obtain ⟨n,nr⟩:=Ultra.exists_at ar
  have m:=own _ (designate nr.gr i _ he)
  have fx:Germ.lift A X (name i e)=C.x₀ A i:=by
    apply (agree_iff A _ _).mpr
    exact A.more a (fun n y=>by
      change C.x (J.board n) (u n (name i e))=C.x (J.board n) (name i (J.row n))
      rw [← y.1,name_rename])
  have fy:Germ.lift A Y (name i e)=C.y₀ A i:=by
    apply (agree_iff A _ _).mpr
    exact A.more a (fun n y=>by
      change C.y (J.board n) (u n (name i e))=C.y (J.board n) (name i (J.row n))
      rw [← y.1,name_rename])
  rw [←fx,←fy]
  exact m

end Fleet
end Harbor
end
end Aperture101.Motion

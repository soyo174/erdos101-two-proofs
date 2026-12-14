import ApertureHorn101
import ApertureBean101
import HeronPin101
/- At a moving generic edge a pinned three-velocity support cannot carry the same polynomial. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Array101.Wave (Strong)
variable {σ:List V} {B:List (Quad V)} {X' Y':Nat→V→K} {W':Nat→Quad V→K×K}
  {F:Nat→ChartCoef K} {e':Quad V}

theorem packet_thin (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat):
    ∃N:Nat,∀M m B:Nat,Thin (V:=V) R B (Packet R m d N M):=by
  obtain ⟨N,pin⟩:=Array101.Heron.pin law cg bar cp R d (2*d)
  refine ⟨N,?_⟩
  intro M m B
  apply certify law cg bar cp (2*(2*M+1)) (by omega)
  intro J C A h f g
  apply C.constrained (characteristic K) g
  unfold passing at g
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
    have y:=C.transport (A:=A) (m:=m) (X':=X) (Y':=Y) (W':=W) (F:=f) (e':=i)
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
  apply C.seven_clash h z (by simp [L];omega) c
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

end Pendulum

end
end Aperture101.Motion

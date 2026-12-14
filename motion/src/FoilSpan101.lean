import FoilBlock101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

abbrev Pair (K:Type):= K×K

def cross (p q:Pair K) := p.1*q.2-p.2*q.1
def dif (p q:Pair K) : Pair K := (p.1-q.1,p.2-q.2)
def area (p q r:Pair K) := cross (dif p r) (dif q r)

variable {A B C D F G Q:Pair K}

theorem swap (h:cross A B=0) : cross B A=0:=by
  unfold cross at *
  grind

theorem apart (h:cross A B≠0) (u:cross A C=0) (v:cross B C=0) : C=(0,0) := by
  have f:cross A B*C.1 = A.1*(0-cross B C)+B.1*cross A C := by unfold cross; grind
  have g:cross A B*C.2 = A.2*(0-cross B C)+B.2*cross A C := by unfold cross; grind
  rw [u,v] at f g
  exact Prod.ext (by grind) (by grind)

theorem meet (h:cross (dif A Q) (dif B Q)≠0)
    (p:cross (dif A Q) (dif C Q)=0)
    (q:cross (dif B Q) (dif C Q)=0) : C=Q:=by
  have f:=apart h p q
  unfold dif at f
  exact Prod.ext (by grind) (by grind)

theorem trap (h:cross (dif A Q) (dif B Q)≠0)
    (fd:F.1≠G.1) (dd:D.1≠G.1)
    (ag:cross (dif A Q) (dif G Q)=0)
    (bg:cross (dif B Q) (dif G Q)=0)
    (af:cross (dif A Q) (dif F Q)=0)
    (bd:cross (dif B Q) (dif D Q)=0)
    (cf:cross (dif C Q) (dif F Q)=0)
    (cd:cross (dif C Q) (dif D Q)=0) : Q=C:=by
  have g:=meet h ag bg
  have ca:cross (dif C Q) (dif A Q)=0:=by
    apply Classical.byContradiction
    intro h'
    have r:=meet h' cf af
    exact fd (congrArg Prod.fst (r.trans g.symm))
  have cb:cross (dif C Q) (dif B Q)=0:=by
    apply Classical.byContradiction
    intro h'
    have r:=meet h' cd bd
    exact dd (congrArg Prod.fst (r.trans g.symm))
  exact (meet h (swap ca) (swap cb)).symm

theorem wedge (h:area A B C≠0)
    (df:D.1≠F.1) (dg:D.1≠G.1) (fg:F.1≠G.1)
    (af:cross (dif A Q) (dif F Q)=0)
    (ag:cross (dif A Q) (dif G Q)=0)
    (bd:cross (dif B Q) (dif D Q)=0)
    (bg:cross (dif B Q) (dif G Q)=0)
    (cd:cross (dif C Q) (dif D Q)=0)
    (cf:cross (dif C Q) (dif F Q)=0) : Q=A ∨ Q=B ∨ Q=C:=by
  by_cases p:cross (dif A Q) (dif B Q)≠0
  · exact Or.inr (Or.inr (trap p fg dg ag bg af bd cf cd))
  by_cases q:cross (dif A Q) (dif C Q)≠0
  · exact Or.inr (Or.inl (trap q (Ne.symm fg) df af cf ag cd bg bd))
  have r:cross (dif B Q) (dif C Q)≠0:=by unfold area dif cross at *;grind
  exact Or.inl (trap r (Ne.symm dg) (Ne.symm df) bd cd bg cf ag af)

end
end Array101.Foil
#print axioms Array101.Foil.wedge
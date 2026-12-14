import FoilField101
import SailPlot101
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

def angle (x:V→K) (X:K) (i:V):=(x i-X)⁻¹
def alt (x y:V→K) (X:K) (i:V):=angle x X i*y i

theorem invert {Y Z : K} (u:Y≠X) (v:Z≠X) (w:Y≠Z) :
    (Y-X)⁻¹≠(Z-X)⁻¹:=by
  have:=Field.inv_mul_cancel (by grind:Y-X≠0)
  have:=Field.inv_mul_cancel (by grind:Z-X≠0)
  intro n
  grind

theorem bridge (A:trace t a x y w) (J:trace t j x y w)
    (fixed:∀e∈t,x (j e)=X) (diff:split t a j x) (m:e∈t) :
    alt x y X (a e)=(w e).1+y (j e)*angle x X (a e):=by
  have m₁:=A _ m
  have m₂:=J _ m
  unfold Rail.passes Rail.ht sky at m₁ m₂
  have i:=fixed _ m
  have n:=diff _ m
  unfold alt angle
  have:=Field.inv_mul_cancel (by grind:x (a e)-X≠0)
  grind

theorem shift_block (nd:t.Nodup) (J:trace t j x y w)
    (fix:∀e∈t,x (j e)=X) (q:K×K) :
    (block t (fun e=>(y (j e),(w e).1)) q).length≤(block t w (q.2,q.1-q.2*X)).length:=by
  refine (nd.sublist (show (block t (fun e=>(y (j e),(w e).1)) q).Sublist t
    from OrderCut.sub)).length_le_of_subset ?_
  intro e he
  obtain ⟨r,p⟩:=select_in he
  have g:=J _ r
  have m:=fix _ r
  unfold Rail.passes Rail.ht sky at g
  exact picked.mpr ⟨r,by grind⟩

variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem estimate (frame:Ready s t a b c) (g:Plot t a b c j x y w)
    (fix:∀e∈t,x (j e)=X) (aj:split t a j x) (bj:split t b j x)
    (np:0<s.length)
    (quiet:∀q:K×K,need (toll d)*(block t w q).length<s.length^2) :
    d*Hol.count t (fun e=>¬time_read t (fun i=>y (j i)) (shape a b c (angle x X) e))<s.length^2:=by
  let t₀:=fun i=>y (j i)
  have m:motion t a b c t₀ (angle x X) (alt x y X) (fun e=>(w e).1):=
    fun _ he=>⟨bridge g.one g.four fix aj he,bridge g.two g.four fix bj he,
    bridge g.three g.four fix g.cj he⟩
  have inv {a b:E→V} (z:split t a j x) (v:split t b j x) (k:split t a b x) (e:E) (he:e∈t) :
      angle x X (a e)≠angle x X (b e):=
    invert (by rw [←fix _ he];exact z _ he) (by rw [←fix _ he];exact v _ he) (k _ he)
  exact exposed frame _ m (inv aj bj g.ab) (inv aj g.cj g.ac) (inv bj g.cj g.bc) np
    (fun q=>Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (shift_block frame.nd g.four fix q))
      (quiet _))

end
end Array101.Foil
#print axioms Array101.Foil.estimate
import ApertureScope101
/- Extract a common finite index type on the germ separately for each fixed radius. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}


variable {S T : K→Prop} {q : Nat→K} {R R' : Nat→List K} {N m : Nat}
    {u : Nat→List V} {t' : Nat→List (Quad V)}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem moving {l : List K} (v : V)
    (p : A.p (fun n=>(u n).length≤m ∧ Photo (u n) (t' n) (x n) (y n) (Z n) N))
    (d : Lifted (reduction A K)
      (Scope A S (fun n=>Horizon.book (u n) (t' n) (x n) (y n) (Z n))) l) :
    Seen A S N l := by
  let j := fun n=>no (u n)
  let r := fun n=>readAt v (u n)
  let h := fun n=>(u n).map (j n)
  let b := fun n=>(t' n).map (rowMap (j n))
  let X := fun n=>x n ∘ r n
  let Y := fun n=>y n ∘ r n
  let T := fun n=>Z n ∘ rowMap (r n)
  have pos := A.more p (fun _ g=> freeze g.2.1 g.1)
  obtain ⟨s,_,q⟩ := A.some (tuples (List.range m) m)
    (fun n s=>h n=s) (A.more pos (fun n k=>⟨h n,k.1,rfl⟩))
  obtain ⟨t,_,w⟩ := A.some (tuples (palette (List.range m)) (m*m))
    (fun n t=>b n=t) (A.more pos (fun n k=>⟨b n,k.2,rfl⟩))
  have joint := A.both p (A.both q w)
  refine ⟨Nat,s,t,X,Y,T,?_,?_⟩
  · apply A.more joint
    intro n g
    rw [←g.2.1,←g.2.2]
    exact rename_photo (back v (u n)) g.1.2
  have c : A.p (fun n=>Horizon.book (u n) (t' n) (x n) (y n) (Z n) ⊆
      Horizon.book s t (X n) (Y n) (T n)) := by
    apply A.more joint
    intro n g
    rw [←g.2.1,←g.2.2]
    have same := renamed_book (Z:=Z n) (back v (u n)) g.1.2.1
    exact fun _ i=>same.symm ▸ i
  intro z hz
  obtain ⟨a,mem,lim⟩ := d z hz
  exact ⟨a,fixed_scope A S s t X Y T (Scope.increase S c mem),lim⟩


end
end Aperture101.Germ

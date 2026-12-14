import ApertureWire101
/- Two zero-height anchors and one tall label keep the limiting projection onto both real axes. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}


variable {c₁:Code m→K} {C:Nat→Code m→K}

structure Screen (c:Code m→K) (R:K):Prop where
  witness : ∃p q r:Fin (m+1)→K,
    (∀i,Box (R+1) (p i)) ∧ (∀i,Box (R+1) (q i)) ∧ (∀i,Box (R+1) (r i)) ∧
    p 0+1≤q 0 ∧ survey c p=0 ∧ survey c q=0 ∧ survey c r*survey c r=1

theorem screening (rp:0≤R) (r:Raw s t X Y W R) (fr:Frame s t X Y₀ J R)
    (h:Height s t X Y W) (a:∀i∈s,Y i=survey c₁ (Y₀ i)):
    Screen c₁ R:=by
  obtain ⟨e,u,o⟩:=h.rise
  obtain ⟨i,w,q⟩:=h.tall
  have f (j:Role):survey c₁ (Y₀ (name j e))=0:=by
    rw [←a _ (designate r.gr j e u),r.sh _ u _ (chosen j e),o]
    simp only [Semiring.zero_mul,Semiring.add_zero]
  refine ⟨_,_,_,fun i=>room r fr rp i _ (r.gr.g.vertices _ u).1,
    fun i=>room r fr rp i _ (r.gr.g.vertices _ u).2.1,fun j=>room r fr rp j _ w,
    ?_,f .A,f .B,?_⟩
  · rw [fr.first,fr.first]
    exact (r.gp _ u _ u).1
  rw [←a _ w]
  grind

theorem survey_limit {q:Fin (m+1)→K} {Q:Nat→Fin (m+1)→K}
    (a:SequenceNear C c₁) (b:SequenceNear Q q):
    Follows free (fun n=>survey (C n) (Q n)) (survey c₁ q):=by
  exact follows_add (a none) (Borsuk.dot_limit
    (X:=fun n i=>C n (some i)) (a₀:=fun i=>c₁ (some i)) (fun i=>a _) b)

theorem out_of_shade (cp:Supremum K) (a:SequenceNear C c₁)
    (w:∀n,Screen (C n) R):∃q:Fin (m+1)→K,q 0=0 ∧ linear c₁ q≠0:=by
  let P n:=(w n).witness.choose
  let Q n:=(w n).witness.choose_spec.choose
  let T n:=(w n).witness.choose_spec.choose_spec.choose
  have h n : (∀i,Box (R+1) (P n i)) ∧ (∀i,Box (R+1) (Q n i)) ∧
      (∀i,Box (R+1) (T n i)) ∧ P n 0+1≤Q n 0 ∧ survey (C n) (P n)=0 ∧
      survey (C n) (Q n)=0 ∧ survey (C n) (T n)*survey (C n) (T n)=1:=
    (w n).witness.choose_spec.choose_spec.choose_spec
  obtain ⟨p,u⟩:=follows_pack (P₂:=P) cp (fun n=>(h n).1)
  obtain ⟨q,v⟩:=follows_pack (P₂:=Q) cp (fun n=>(h n).2.1)
  obtain ⟨t,k⟩:=follows_pack (P₂:=T) cp (fun n=>(h n).2.2.1)
  have g:=unit_near (u 0) (v 0) (free.all (fun n=>(h n).2.2.2.1))
  have ep:=same_limit (survey_limit a u) (Follows.fixed free 0)
    (Germ.right free _ _ (fun n=>(h n).2.2.2.2.1))
  have eq:=same_limit (survey_limit a v) (Follows.fixed free 0)
    (Germ.right free _ _ (fun n=>(h n).2.2.2.2.2.1))
  have et:=same_limit ((survey_limit a k).prod (survey_limit a k)) (Follows.fixed free 1)
    (Germ.right free _ _ (fun n=>(h n).2.2.2.2.2.2))
  let r:=(t 0-p 0)*(q 0-p 0)⁻¹
  let z:=inline p q r
  have hr:z 0=t 0:=by
    unfold z inline r
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show q 0-p 0≠0 by grind)]
    grind
  have hl:=linear_good c₁
  have hz:survey c₁ z=0:=by
    unfold survey at ep eq ⊢
    unfold z inline
    rw [hl,minus_linear hl];grind only
  refine ⟨fun i=>t i-z i,by change t 0-z 0=0;rw [hr];grind,?_⟩
  rw [minus_linear hl]
  unfold survey at hz et
  grind only

theorem gaze (cp:Supremum K) (cost:∀n i,Box (budget J R i) (C n i))
    (s:∀n,Screen (C n) R):
    ∃c:Code m→K,SequenceNear C c ∧ ∀v:Bool→K,∃p:Fin m×Bool→K,rays c p=v:=by
  have l (i:Code m):∃x,Follows free (fun n=>C n i) x:=
    Germ.bounded cp (free.all (fun n=>cost n i))
  let c:=fun i=>(l i).choose
  have a:SequenceNear C c:=fun i=>(l i).choose_spec
  exact ⟨c,a,rays_onto (out_of_shade cp a s)⟩

end Ridge
end
end Aperture101.Motion

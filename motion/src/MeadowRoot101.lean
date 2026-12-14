import MeadowPath101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

theorem implicit_step (cp:Supremum K) (G:Nat→K→K) (s:Nat→K) (y:K)
    (h:A.p (fun n=>s n≠0)) (b:β≠0) (e:α+β*γ=0)
    (reg:∀n z,Regular A (G n) z)
    (rate:∀v:Nat→K,∀t:K,Follows A v t→Turn A s (fun n=>G n (y+s n*v n)) 0 (α+β*t)):
    ∃v:Nat→K,Turn A s v y γ ∧ A.p (fun n=>G n (v n)=0):=by
  let P:=fun (n:Nat) (t:K)=>G n (y+s n*t)*(s n)⁻¹
  have r (i:Nat) (u:K):Regular A (P i) u:=by
    intro q m
    exact (reg i (y+s i*u) _ (approaching (Follows.fixed A y)
      ((Follows.fixed A _).prod m))).prod (Follows.fixed A _)
  have l (u:K):Follows A (fun n=>P n u) (α+β*u):=by
    obtain ⟨v,w,z⟩:= rate _ _ (Follows.fixed A u)
    refine aligned w (A.more (A.both z h) ?_)
    rintro n ⟨j,k⟩
    have := Field.mul_inv_cancel k
    unfold P;grind
  have z₁:α+β*(γ-1)≠0:=by grind
  have z₂:α+β*(γ+1)≠0:=by grind
  have near:A.p (fun i=>∃v,Interior (γ-1) (γ+1) v ∧ G i (y+s i*v)=0):=by
    refine A.more (A.both h (A.both (Bend.preserves (l _) z₁) (Bend.preserves (l _) z₂))) ?_
    rintro n ⟨q,u,v⟩
    unfold Bend.Sign at *
    obtain ⟨t,p,d⟩:=Bend.jump cp (r n) (show γ-1<γ+1 by grind)
      (by unfold Bend.Sign;grind) (by grind) (by grind)
    have :=Field.mul_inv_cancel q
    refine ⟨t,p,?_⟩
    unfold P at d;grind
  let v:=fun n=>if m:∃w,Interior (γ-1) (γ+1) w ∧ G n (y+s n*w)=0 then choose m else γ
  have p:A.p (fun n=>Interval (γ-1) (γ+1) (v n) ∧ G n (y+s n*v n)=0):=by
    refine A.more near ?_
    intro n j
    simp only [v,dif_pos j]
    have :=choose_spec j
    exact ⟨⟨Std.le_of_lt this.1.1, Std.le_of_lt this.1.2⟩,this.2⟩
  obtain ⟨t,_,u⟩:=clamp cp (A.more p fun _ h=>h.1)
  have z:=A.more p fun _ h=>h.2
  have f:α+β*t=0:=(rate _ _ u).still h z
  rw [show t=γ by grind] at u
  exact ⟨_,Turn.shift y s u,z⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.implicit_step
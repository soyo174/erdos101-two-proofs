import MeadowFinish101
namespace Array101.Reed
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


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

def rung (H δ:K) (i:Nat):K:= -H+(i:K)*δ

theorem within (cp:Supremum K) (H:K) (p:0<δ):
    ∃n:Nat,∀x:K,Box H x→∃i∈List.range n,Box δ (x-rung H δ i):=by
  obtain ⟨n,h⟩:=arch cp ((H+H)*δ⁻¹)
  have w:=OrderedRing.mul_lt_mul_of_pos_right h p
  have :=Field.inv_mul_cancel (show δ≠0 by grind)
  have z (j:Nat) (x:K) (a: -H≤x) (b:x<rung H δ j):∃i∈List.range j,Box δ (x-rung H δ i):=by
    induction j with
    | zero=>
      simp only [rung,Semiring.natCast_zero,Semiring.zero_mul] at b;grind
    | succ j ih=>
      by_cases le:x<rung H δ j
      · obtain ⟨i,s,k⟩:=ih le
        exact ⟨i,List.mem_range.mpr (by have:=List.mem_range.mp s;omega),k⟩
      refine ⟨j,List.mem_range.mpr (by omega),?_⟩
      unfold rung at le b ⊢
      rw [Semiring.natCast_succ] at b
      unfold Box;grind
  refine ⟨n,fun x a=>z _ _ a.1 ?_⟩
  unfold rung
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show δ≠0 by grind)] at w
  unfold Box at a;grind

theorem cast_le (e:m≤n) : (m:K)≤(n:K):=by
  induction e with
  | refl=>exact Std.le_refl _
  | step _ ih=>rw [Semiring.natCast_succ];grind

theorem rung_le (a:0<δ) (b:H<(B:K)) (c:rung c₀ δ m-rung c₀ δ n≤H*δ): m≤n+B:=by
  apply Nat.le_of_not_ge
  intro p
  have hh:=cast_le (K:=K) p
  rw [Semiring.natCast_add] at hh
  have hz:=OrderedRing.mul_lt_mul_of_pos_right (show H+(n:K)<(m:K) by grind) a
  unfold rung at c;grind


def band (m B:Nat):List Nat:=
  (List.range (2*B+1)).map fun j=> m-B+j

theorem in_band (p:m≤n+B) (q:n≤m+B): m∈band n B:=by
  apply List.mem_map.mpr
  exact ⟨m-(n-B),List.mem_range.mpr (by omega),by omega⟩

def square (B:Nat) (i:Nat×Nat):=box (band i.1 B) (band i.2 B)
def budget (B:Nat):Nat:=(2*B+1)^2
theorem square_length (i:Nat×Nat):(square B i).length=budget B:=by
  simp only [square,band,box_length,List.length_map,List.length_range,budget,Nat.pow_two]

end
end Array101.Reed
#print axioms Array101.Reed.square_length
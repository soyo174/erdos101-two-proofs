import WaveMatch101
namespace Array101.Wave
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)

def uneven (z:V→K) (C:K) (L:List Role) (e:Quad V):=
  ∃i∈L,∃j:Role,C*rad (z (name i e))<rad (z (name j e))

theorem bundle (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (L:List Role) (hR:0≤R) (hd:0<d) :
    ∃m:Nat,0<m ∧ ∃C:K,1≤C ∧ ∀{s:List V} {t:List (Quad V)}
      {x y z:V→K} {w:Quad V→K×K} {S T:Quad V→K},
      m≤s.length→Raw s t x y w R→Lift t x z S T→
      d*count t (uneven z C L)<s.length^2:=by
  induction L generalizing d with
  | nil=>
    refine ⟨1,by omega,1,by grind,?_⟩
    intro s t x y z w S T big _ _
    have c:count t (uneven z 1 [])=0:=by
      apply List.length_eq_zero_iff.mpr
      exact List.eq_nil_iff_forall_not_mem.mpr (fun _ h=>by
        obtain ⟨i,hi,_⟩:=(select_in h).2
        simp at hi)
    rw [c,Nat.mul_zero];exact Nat.pow_pos big
  | cons a as ih=>
    obtain ⟨m,h,C,hc,r⟩:=match_marks law cg bar cp R (2*d) a hR (by omega)
    obtain ⟨n,p,E,q,b⟩:=ih (2*d) (by omega)
    refine ⟨m+n,by omega,C+E,by grind,?_⟩
    intro s t x y z w S T big raw lift
    have y₁:=r (by omega:s.length≥m) raw lift
    have y₂:=b (by omega:s.length≥n) raw lift
    let A:=fun e=>∃i:Role,C*rad (z (name a e))<rad (z (name i e))
    have count0:count t (uneven z (C+E) (a::as)) ≤ count t A+count t (uneven z E as):=by
      rw [count_total,count_total,count_total,←total_plus]
      apply total_mono
      intro e _
      have o:uneven z (C+E) (a::as) e → A e ∨ uneven z E as e:=by
        rintro ⟨i,f,j,g⟩
        have u:=mag_nonneg (z (name i e))
        rcases List.mem_cons.mp f with rfl|m
        · exact .inl ⟨j,Std.lt_of_le_of_lt
            (OrderedRing.mul_le_mul_of_nonneg_right (show C≤C+E by grind) u) g⟩
        exact .inr ⟨i,m,j,Std.lt_of_le_of_lt
          (OrderedRing.mul_le_mul_of_nonneg_right (show E≤C+E by grind) u) g⟩
      unfold yes;grind
    have v:=Nat.mul_le_mul_left d count0
    rw [Nat.mul_add] at v
    change 2*d*count t A<s.length^2 at y₁
    rw [Nat.mul_assoc] at y₁ y₂
    omega

end
end Array101.Wave

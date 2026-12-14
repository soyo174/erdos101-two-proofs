import LinnetFan101
namespace Array101.Linnet
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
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
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

open Array101.Lark Array101.Bird
open Aperture101.Motion (Jet)
variable {J₀:V→Jet K} {A₁ A₂ U Q:V→Prop} {V₁:List V} {E₁:List (Quad V)}

theorem steady (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃m q:Nat,0<q ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},m≤s.length→Raw s t x y w R→
      Strong s t d→∀P:V→Prop,s.length≤B*count s P→
      4*d*count s (fun v=>¬Ticket s t R P q v) < s.length:=by
  let D:=d+B
  obtain ⟨m,h⟩:=passage_rate law cg bar cp R (Wave.budget D (4*d)) rp (by
    unfold Wave.budget D;repeat' first|apply Nat.mul_pos|omega)
  let f:=fun i=>(h i).choose
  have a:∀i,i≤f i:=fun i=>(h i).choose_spec.1
  let U:=climb f 1
  refine ⟨m,U (Wave.budget D (4*d)+1),climb_mono a 1 (Nat.zero_le _),?_⟩
  intro s t x y w big g c P lo
  have cd:Strong s t D:=fun p=>Nat.le_trans (c p) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  let Q:=fun i=>Ticket s t R P (U i)
  refine cascade (B:=4*d) cd (sides g.gr).2.2 Q ?_ ?_ ?_
  · intro i
    exact (h (U i)).choose_spec.2 big g P
  · exact Nat.le_trans lo (Nat.le_trans (Nat.mul_le_mul_left B (count_mono s (q:=Q 0)
      (fun _ v e=>penny v e))) (Nat.mul_le_mul_right _ (show B≤2*D by unfold D;omega)))
  exact fun i j q v p=>p.weaken (climb_mono a 1 q)

end
end Array101.Linnet
#print axioms Array101.Linnet.steady
import WavePinch101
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

theorem extend {x y:K} (C:K) (a:rad y≤R) (b:rad x≤R) (s:rad u₀≤C*rad v₀) :
    rad (u₀*(x-y)+v₀) ≤ (2*R*C+1)*rad v₀:=by
  have h:=rad_add (u₀*(x-y)) v₀
  rw [mag_mul] at h
  have p:rad (x-y)≤2*R:=by unfold rad at *;grind
  have q:=OrderedRing.mul_le_mul_of_nonneg_left p (mag_nonneg u₀)
  have g:=OrderedRing.mul_le_mul_of_nonneg_right s (show 0≤2*R by have:=mag_nonneg x;grind)
  grind

theorem match_marks (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (o:Role) (hR:0≤R) (hd:0<d) :
    ∃m:Nat,0<m ∧ ∃C:K,1≤C ∧ ∀{s:List V} {t:List (Quad V)}
      {x y z:V→K} {w:Quad V→K×K} {S T:Quad V→K},
      m≤s.length→Raw s t x y w R→Lift t x z S T→
      d*count t (fun e=>∃i:Role,C*rad (z (name o e))<rad (z (name i e))) < s.length^2:=by
  obtain ⟨m,h,C,hc,r⟩:=sharpen law cg bar cp R d o hR hd
  have p:=OrderedRing.mul_le_mul_of_nonneg_left (show 0≤C by grind) hR
  refine ⟨m,h,2*R*C+1,by grind,?_⟩
  intro s t x y z w S T big raw l
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d ?_) (r big raw l)
  refine List.Nodup.length_le_of_subset (raw.gr.nd.filter _) ?_
  intro e he
  obtain ⟨u,i,v⟩:=Abel.selected.mp he
  refine Abel.selected.mpr ⟨u,?_⟩
  apply Classical.byContradiction
  intro no
  have b:rad (S e)≤C*rad (z (name o e)):=by grind
  have yq:=extend C ((rad_box _ _).mpr (raw.bx _ (designate raw.gr o e u)))
    ((rad_box _ _).mpr (raw.bx _ (designate raw.gr i e u))) b
  rw [←(z_link raw l u o i).1] at yq
  exact Std.not_lt.mpr yq v

end
end Array101.Wave
#print axioms Array101.Wave.match_marks

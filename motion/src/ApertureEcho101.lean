import ApertureRay101
import PalmDiffuse101
/- Echoes of limiting division ratios lift to uniformly separated ordinary ranks. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ranks_coincide (r:Sheet V K B D) (q:Role) (e:Quad V) :
    ordinal r.W r.Z (name q) e = address r q e := by
  unfold ordinal count earlier address index star part slope
  rw [List.filter_filter]
  congr 2
  funext f
  by_cases p:name q e=name q f
  · simp [p]
  simp [p,Ne.symm p]

theorem Pass.lift (h:Pass A R P T p z) (m:Tracks A R z a) (q:Role) (w:List Key)
    (k:Nat) (pos:0<ε) :
    A.p (fun n=>(echoes a q w k).length ≤ count (R n).W
        (revisit (R n).W (R n).Z (R n).x ε k (name q) (path R z w n))) := by
  let y := fun n i=>path R z (trail w q i) n
  let f := path R z w
  let v := fun n=>revisit (R n).W (R n).Z (R n).x ε k (name q) (f n)
  let U := echoes a q w k
  have e := A.every U (fun n i=>y n i ∈ part (R n).W (v n) ∧
      address (R n) q (y n i)=address (R n) q (f n)+i) (by
    intro i u
    obtain ⟨b,d⟩ := mem.mp u
    have a := List.mem_range.mp b
    apply A.more (A.both (h.coherent w q i) (m.repeated d pos))
    intro n g
    refine ⟨mem.mpr ⟨g.1.1,g.1.2.1,?_,g.2⟩,g.1.2.2⟩
    unfold Local.Within
    rw [ranks_coincide,ranks_coincide]
    have t : address (R n) q (y n i)=address (R n) q (f n)+i := g.1.2.2
    omega)
  apply A.more e
  intro n g
  have nd : (U.map (y n)).Nodup := by
    apply injective_map101 (cell List.nodup_range)
    intro i b j c eq
    have l := (g i b).2
    rw [eq,(g j c).2] at l
    omega
  have sub:U.map (y n)⊆part (R n).W (v n) := by
    intro i m
    obtain ⟨_,u,rfl⟩ := List.mem_map.mp m
    exact (g _ u).1
  have b := nd.length_le_of_subset sub
  rw [List.length_map] at b
  exact b

theorem Pass.lift_both (h:Pass A R P T p z) (m:Tracks A R z a) (k Q:Nat)
    (u : k ≤ Q * (echoes a .A w k).length)
    (v : k ≤ Q * (echoes a .B w k).length) (pos:0<ε) :
    A.p (fun n=>returns (R n).W (R n).Z (R n).x ε k Q (path R z w n)) :=
  A.more (A.both (h.lift m .A w k pos) (h.lift m .B w k pos))
    (fun _ g=>⟨Nat.le_trans u (Nat.mul_le_mul_left _ g.1),
               Nat.le_trans v (Nat.mul_le_mul_left _ g.2)⟩)

end
end Aperture101.Meridian

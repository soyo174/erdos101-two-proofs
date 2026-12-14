import ApertureJuncture101
/- Every preassigned affine blown-up ordinate remains a rolewise observable of the corresponding incidence. -/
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

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

open Array101.Abel.Palette


open Sundial
variable {u w₀:K} {γ₀ δ₀ η₀:Nat→K} {base:V}

def lensHeight (R:Nat→Sheet V K B D) (γ δ η:Nat→K) : Meter V K :=
  fun n i=>γ n*(R n).y i-δ n*(R n).x i-η n

def screenLine (A:Ultra) (R:Nat→Sheet V K B D) (z:Nat→Quad V) (γ δ η:Nat→K) (u w:K) :=
  Follows A (fun n=>γ n*((R n).Z (z n)).1-δ n) u ∧
  Follows A (fun n=>γ n*((R n).Z (z n)).2-η n) w

theorem screenLine.height (g:screenLine A R z γ₀ δ₀ η₀ u w₀) (i:touched A R z)
    (p:Person A R z v t) (q:Role) :
    Follows A (testedAt (lensHeight R γ₀ δ₀ η₀) z q) (u*v q+w₀) := by
  have f:=follows_add (g.1.prod (p.witnessed q)) g.2
  intro ε e
  apply A.more (A.both i (f ε e))
  intro n r
  have h:=(R n).all.arena.shines _ r.1 (name q (z n)) (by
    cases q <;> simp [name,CapBall101.convert,CapRoles101.Quad.Uses])
  have b:=r.2
  unfold testedAt lensHeight
  rw [h]
  unfold Box at *
  grind

theorem screenLine.known (g:screenLine A R z γ₀ δ₀ η₀ u w₀) (i:touched A R z)
    (p:Person A R z v t) (q:Role) (f:lensHeight R γ₀ δ₀ η₀∈seed m) :
    knows cp (network cp base A R L seed) A z q (u*v q+w₀) :=
  known_seed (full_under cp R L (neutral cp base A R L seed) m (List.mem_append_left _ f))
    (g.height i p q)

theorem Person.apart (p:Person A R z v t) (e:q≠l') : v q≠v l' := by
  have a:=p.meets
  cases q <;> cases l' <;> grind [CrossValue]

theorem Satellite.duo (j:Satellite cp seed A R z v) (i:touched A R z)
    (p:Person A R z v t) (e:q≠l') :
    Unlinked (permanent cp seed A) (knows cp seed A z q) (knows cp seed A z l') := by
  have r:Germ.Close A R z z:=by
    refine ⟨4,A.more i ?_⟩
    intro n h
    have k:=(R n).all
    exact Horizon.close_self k.arena.graph k.thin k.arena.shines k.arena.gap h
  exact j q z i r l' _ (p.witnessed _) (p.apart e)

theorem Satellite.diverse (j:Satellite cp seed A R z v) (i:touched A R z)
    (p:Zenith cp seed A S R z v t)
    (g:∀q:Role,knows cp seed A z q (u*v q+w₀)) :
    Diverse (permanent cp seed A) u w₀ v := by
  have values (q:Role):∀a∈[v q,u*v q+w₀],knows cp seed A z q a:=by
    intro a m
    simp at m
    rcases m with rfl|rfl
    · exact p.own _
    exact g q
  intro a b n r s
  exact (j.duo i p.toPerson n).independent (known_base _ _ _ _ _) (known_base _ _ _ _ _)
    (permanent_under _ _ _ _ _) (permanent_under _ _ _ _ _) (values a) (values b) r s

theorem Zenith.pin (p:Zenith cp seed A S R z v t)
    (nd:∀q,¬permanent cp seed A (v q))
    (m:∀q,FlatPoint (permanent cp seed A) u w₀ v q) :
    permanent cp seed A u ∧ permanent cp seed A w₀ :=
  masked_four cp (permanent_base cp seed A) (fun _=>permanent_closed) p.split
    (fun i j e=>p.toStation.freePair e (nd i) (nd j)) m

theorem Satellite.pin_pair (j:Satellite cp seed A R z v) (i:touched A R z)
    (p:Zenith cp seed A S R z v t)
    (g:∀q:Role,knows cp seed A z q (u*v q+w₀))
    (fixed:Dep (permanent cp seed A) (crossRatio v))
    (e:q≠l') (a:FlatPoint (permanent cp seed A) u w₀ v q)
    (b:FlatPoint (permanent cp seed A) u w₀ v l') :
    permanent cp seed A u ∧ permanent cp seed A w₀ :=
  diverse_four cp (permanent_base cp seed A) (fun _=>permanent_closed) p.toPerson.meets
    (permanent_closed fixed) (p.three fixed) (j.diverse i p g) e a b

theorem screenLine.pin_pair (g:screenLine A R z γ₀ δ₀ η₀ u w₀) (i:touched A R z)
    (f:lensHeight R γ₀ δ₀ η₀∈seed m)
    (p:Zenith cp (network cp base A R L seed) A S R z v t)
    (j:Satellite cp (network cp base A R L seed) A R z v)
    (e:q≠l') :
    let U:=permanent cp (network cp base A R L seed) A
    Dep U (crossRatio v) → FlatPoint U u w₀ v q → FlatPoint U u w₀ v l' → U u ∧ U w₀ :=
  fun h a b=>j.pin_pair i p (fun r=>g.known i p.toPerson r f) h e a b

end
end Aperture101.Meridian

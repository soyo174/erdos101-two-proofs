import ApertureParallax101
/- A nonpermanent dual location on every observed blow-up has two free coordinates; no condition on cross-ratio. -/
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

def Immutable (T:K→Prop) (u w:K) (v:Role→K) (i:Role) :=
  T (v i) ∧ T (u*v i+w)

theorem Zenith.uniform_height (p:Zenith cp seed A S R z v t)
    (g:∀q:Role,knows cp seed A z q (u*v q+w₀))
    (e:q≠l') :
    let U:=permanent cp seed A
    ¬(U u ∧ U w₀) → ¬Free U [u,w₀] →
    FlatPoint U u w₀ v q → FlatPoint U u w₀ v l' →
    Immutable U u w₀ v q ∨ Immutable U u w₀ v l' := by
  intro T no f a b
  let h:=permanent_base cp seed A
  have pick (i:Role) (k:FlatPoint T u w₀ v i) (m:¬Immutable T u w₀ v i) :
      ∃x,knows cp seed A z i x ∧ ¬T x ∧ Dep (Gen T [u,w₀]) x:=by
    have r:=meets_curve cp h (fun _=>permanent_closed) no k
    by_cases l:T (v i)
    · exact ⟨_,g i,fun y=>m ⟨l,y⟩,second_height r⟩
    exact ⟨_,p.own i,l,r⟩
  apply Classical.byContradiction
  intro off
  obtain ⟨x,gx,kx,dx⟩:=pick q a (fun m=>off (.inl m))
  obtain ⟨y,gy,ky,dy⟩:=pick l' b (fun m=>off (.inr m))
  exact squeeze_plane h f dx dy (p.toStation.cross_A e gx gy kx ky)

theorem Satellite.location (j:Satellite cp seed A R z v) (i:touched A R z)
    (p:Zenith cp seed A S R z v t)
    (g:∀q:Role,knows cp seed A z q (u*v q+w₀)) :
    let U:=permanent cp seed A
    (U u ∧ U w₀) ∨ Free U [u,w₀] := by
  intro T
  by_cases m:T u ∧ T w₀
  · exact .inl m
  have d:=permanent_base cp seed A
  apply Or.inr
  apply two_free_points d (j.diverse i p g)
  intro a b c ab ac bc x y w f
  have h (a b:Role) (e:a≠b) (r:Immutable T u w₀ v a) (s:Immutable T u w₀ v b) : False :=
    m (two_heights d r.1 s.1 (p.toPerson.apart e) r.2 s.2)
  rcases p.uniform_height g ab m f x y with l|l
  · rcases p.uniform_height g bc m f y w with r|r
    · exact h _ _ ab l r
    exact h _ _ ac l r
  · rcases p.uniform_height g ac m f x w with r|r
    · exact h _ _ ab r l
    exact h _ _ bc l r

theorem screenLine.location (g:screenLine A R z γ₀ δ₀ η₀ u w₀) (i:touched A R z)
    (f:lensHeight R γ₀ δ₀ η₀∈seed m)
    (p:Zenith cp (network cp base A R L seed) A S R z v t)
    (j:Satellite cp (network cp base A R L seed) A R z v) :
    let U:=permanent cp (network cp base A R L seed) A
    (U u ∧ U w₀) ∨ Free U [u,w₀] :=
  j.location i p (fun r=>g.known i p.toPerson r f)

end
end Aperture101.Meridian

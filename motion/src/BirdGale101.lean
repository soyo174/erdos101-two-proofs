import BirdField101
import ChimeSaturate101
import ApertureSilent101
namespace Array101.Bird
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
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

open Array101.Chime
open Aperture101.Motion (Diff Flux Keeps)
variable {s₁ s₂:List V} {r r' r₁ r₂:List K} {q₁ D H₀ g₀ b h₀:Nat} {T₁' : List (Quad V)}

def Same (S T:K→Prop):=
  Below S T ∧ FiniteOver S T ∧
  (∀D:Diff S,∃E:Diff T,Keeps D E) ∧
  (∀f g:K→K,Flux T f→Flux T g→(∀z,S z→f z=g z)→∀z,T z→f z=g z)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nested_gen (a:r₁⊆r₂) (S:K→Prop):
    Gen (Gen S r₁) r₂=Gen S r₂:=by
  funext z
  exact propext ⟨fun h=>Gen.into (Gen.base _ _) (Gen.down (.self S) a)
    (fun _ t=>Gen.has S t) h,fun h=>Gen.down (Gen.sub S _) (List.Subset.refl _) h⟩

theorem synonymous (h:FiniteOver (Gen U r₁) (Gen U r₂)) (i:r₁⊆r₂):
    Same (Gen U r₁) (Gen U r₂):=by
  have b:=Gen.base U r₁
  have c:=Gen.base U r₂
  have d:=Gen.down (.self U) i
  refine ⟨d,h,?_,?_⟩
  · intro D
    have u:=Motion.grow (Motion.characteristic K) b D r₂
    rw [nested_gen i] at u
    exact u
  intro f g p q r z hz
  have a:=(p.difference q 1).algebraic (Motion.characteristic K) b c d hz
    (fun _ t=>by simp only [r _ t];grind) (h.dep b c hz)
  change f z - 1 * g z = 0 at a
  grind

theorem passage (p:Propagates s t x y w B) (U:K→Prop)
    (i:s₁⊆s) (n:s₁.Nodup) (v:l⊆t) (a:s.length≤B*s₁.length):
    Same (Gen U (values s₁ l x y w)) (Gen U (values s t x y w)):=by
  have h:=Horizon.smaller (x:=x) (y:=y) (Z:=w) i v
  let A:=Gen U (values s₁ l x y w)
  have k:∀z∈values s₁ l x y w,A z:=fun _ j=>Gen.has _ j
  have j:=Horizon.listed.mp k
  have b:=p A (Gen.base _ _) (Nat.le_trans a (Nat.mul_le_mul_left B
    (n.length_le_of_subset (show s₁ ⊆ Hol.select s (fun i=>A (x i) ∧ A (y i))
      from fun _ t=>selected.mpr ⟨i t,j.1 _ t⟩))))
  change FiniteOver A (Gen (Gen U (Horizon.book s₁ l x y w)) (Horizon.book s t x y w)) at b
  rw [nested_gen h] at b
  exact synonymous b h

section
variable {K:Type} [Field K] {S:K→Prop} {l m:List K}

theorem minimal (S:K→Prop) (l:List K):
    ∃g:List K,FiniteOver (Gen S g) (Gen S l) ∧ ∀w:List K,
      FiniteOver (Gen S w) (Gen S l)→g.length≤w.length:=by
  let A:=fun g:List K=>FiniteOver (Gen S g) (Gen S l)
  suffices ∀n:Nat,∀a:List K,A a→a.length≤n→∃g:List K,A g ∧ ∀w:List K,A w→g.length≤w.length from
    this l.length l (.self _) (Nat.le_refl _)
  intro n
  induction n with
  | zero=>exact fun g k h=>⟨g,k,fun _ _=>by omega⟩
  | succ n ih=>
    intro g k h
    by_cases ok:∀w:List K,A w→g.length≤w.length
    · exact ⟨g,k,ok⟩
    obtain ⟨w,nk⟩:=Classical.not_forall.mp ok
    have a:A w:=Classical.byContradiction (fun q=>nk (fun t=>(q t).elim))
    exact ih w a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
      (Nat.lt_of_not_ge (fun t=>nk (fun _=>t))) h))

def cost (S:K→Prop) (l:List K) := (minimal S l).choose.length

theorem cost_le (h:FiniteOver (Gen S m) (Gen S l)):cost S l≤m.length:=
  (minimal S l).choose_spec.2 _ h

theorem cost_eq (h:Same (Gen S l) (Gen S m)):cost S l=cost S m:=
  Nat.le_antisymm (cost_le ((minimal S m).choose_spec.1.thin h.1))
    (cost_le ((minimal S l).choose_spec.1.trans (Gen.base _ _) h.2.1))

end

end
end Array101.Bird

#print axioms Array101.Bird.passage
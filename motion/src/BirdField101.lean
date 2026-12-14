import BirdWing101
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

open Aperture101.Motion (jet Diff)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem derivative {x y p q:K} (D:Diff U) (b:Base U) (u:U p)
    (v:U q) (h:U x) (e:y=p*x+q):
    D.fn y=p*D.fn x+D.fn p*x+D.fn q ∧
    D.fn (D.fn y)=p*D.fn (D.fn x)+2*D.fn p*D.fn x+D.fn (D.fn p)*x+D.fn (D.fn q):=by
  have k:D.fn y=p*D.fn x+D.fn p*x+D.fn q:=by
    rw [e,D.add b (b.mul u h) v,D.mul u h];grind
  refine ⟨k,?_⟩
  rw [k,D.add b (b.add (b.mul u (D.val h)) (b.mul (D.val u) h)) (D.val v),
    D.add b (b.mul u (D.val h)) (b.mul (D.val u) h),D.mul u (D.val h),
    D.mul (D.val u) h]
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem true_move (D:Diff U) (b:Base U) (r:Raw s t x y w R)
    (all:∀i∈s,U (x i)) (pair:∀e∈t,U (w e).1 ∧ U (w e).2):
    Travel t x w (fun i=>jet D (x i) (y i)):=by
  constructor
  · intro e he
    refine ⟨D.fn (w e).1,D.fn (w e).2,D.fn (D.fn (w e).1),D.fn (D.fn (w e).2),?_⟩
    intro i
    exact derivative D b (pair e he).1 (pair e he).2
      (all _ (designate r.gr i e he)) (r.sh e he _ (chosen i e))
  intro e he i
  simp only [still,jet]
  rintro ⟨a,g⟩
  rw [a,g,D.zero b];simp

def values (s:List V) (t:List (Quad V)) (x y :V→K) (w:Quad V→K×K):=
  Horizon.book s t x y w

def Propagates (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K) (B:Nat):=
  ∀U:K→Prop,Base U→s.length≤B*count s (fun i=>U (x i) ∧ U (y i))→
    FiniteOver U (Gen U (values s t x y w))

theorem freeze (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (hp:0<B):
    ∃N:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→Raw s t x y w R→Strong s t d→Propagates s t x y w B:=by
  obtain ⟨N,p⟩:=motion law cg bar cp R d B hp
  refine ⟨N,?_⟩
  intro s t x y w n a r U b h
  apply finite_gen b
  intro v hv
  apply Classical.byContradiction
  intro no
  obtain ⟨D,h₀,h₁⟩:=Motion.move_one (Motion.characteristic K) b no hv
  have G:=Gen.base U (values s t x y w)
  have g:∀u∈Horizon.book s t x y w,Gen U (values s t x y w) u:=fun _ h=>Gen.has U h
  obtain ⟨pos,dual⟩:=Horizon.listed.mp g
  let J:=fun i=>jet D (x i) (y i)
  have j:Travel t x w J:=true_move D G a (fun _ h=>(pos _ h).1) dual
  have hh:s.length≤B*count s (still J):=Nat.le_trans h (Nat.mul_le_mul_left _
    (count_mono s (fun _ _ z=>⟨h₀ _ z.1,h₀ _ z.2⟩)))
  have fixed:=p n a r j hh
  have z:∀i∈s,D.fn (x i)=0 ∧ D.fn (y i)=0:=fixed
  have zz:∀e∈t,D.fn (w e).1=0 ∧ D.fn (w e).2=0:=by
    intro e he
    have u(i:Role):D.fn (w e).1*x (name i e)+D.fn (w e).2=0:=by
      have k:=designate a.gr i e he
      have h:=(derivative D G (dual _ he).1 (dual _ he).2 (pos _ k).1
        (a.sh _ he _ (chosen i e))).1
      rw [(z _ k).1,(z _ k).2] at h
      grind
    have h:=gap_apart a.gp he (show Role.A≠.B by intro t;cases t)
    have y₀:=u .A
    have y₁:=u .B
    have m:D.fn (w e).1*(x (name .A e)-x (name .B e))=0:=by grind
    grind
  have zero:∀u∈Horizon.book s t x y w,D.fn u=0:=Horizon.listed.mpr ⟨z,zz⟩
  have:=zero _ hv
  grind


end
end Array101.Bird

#print axioms Array101.Bird.freeze
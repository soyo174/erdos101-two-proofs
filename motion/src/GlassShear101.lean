import WaveForce101
import ApertureCradle101
namespace Array101.Glass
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

def tilt (c:K) (x y:V→K) :=fun i=>8*x i+c*y i

theorem orient_tilt (x y:V→K) (c:K) (u v p:V)
    (h:orient3 (point (tilt c x y) y u) (point (tilt c x y) y v)
      (point (tilt c x y) y p)=0) :
    orient3 (point x y u) (point x y v) (point x y p)=0 := by
  simp only [coord_expr,tilt] at *
  grind

theorem point_tilt (x y:V→K) (c:K) (u:DistinctPoints s (point x y)):
    DistinctPoints s (point (tilt c x y) y):=by
  refine ⟨fun i _=>⟨2,by simp [point];grind⟩,?_⟩
  intro i hi j hj nij
  by_cases eq:tilt c x y i=tilt c x y j
  · by_cases a:y i=y j
    · obtain ⟨f,g,ne⟩:=u.distinct _ hi _ hj nij
      have v:x i=x j:=by unfold tilt at eq;grind
      have h:point x y i=point x y j:=by
        funext l
        simp only [point,v,a]
      exact False.elim (ne (by rw [h];unfold wedge;grind))
    exact ⟨1,2,by simp [wedge,point];grind⟩
  exact ⟨0,2,by simp [wedge,point];grind⟩

theorem chart (r:Raw s t x y w R) (a:K) (small:∀i∈s,Box 3 (a*y i)) :
    ∃W:Quad V→K×K,Raw s t (tilt a x y) y W (8*R+3):=by
  have p (i:Role) (e) (he:e∈t):=small _ (designate r.gr i _ he)
  have gp:Gap dots t (tilt a x y):=by
    intro e he f hf
    obtain ⟨a₁,a₂,a₃⟩:=r.gp _ he _ hf
    have w₁:=p .A _ he
    have w₂:=p .B _ he
    have w₃:=p .C _ he
    have u₁:=p .B _ hf
    have u₂:=p .C _ hf
    have u₃:=p .D _ hf
    simp only [dots,name,Box,tilt] at *
    grind
  have sn:Lift t x (tilt a x y) (fun e=>8+a*(w e).1) (fun e=>a*(w e).2):=by
    intro e he i
    unfold tilt
    rw [r.sh _ he _ (chosen _ e)]
    grind
  have ne:∀e∈t,tilt a x y e.a≠tilt a x y e.b:=by
    intro e he
    have h:tilt a x y e.a+1≤tilt a x y e.b:=(gp _ he _ he).1
    grind
  obtain ⟨W,u⟩:=sn.shine r.sh ne
  have g:=r.gr
  refine ⟨W,⟨⟨point_tilt _ _ _ g.g.points,g.g.properE,g.g.vertices⟩,
    ?_,g.nv,g.nd,g.uq,?_⟩,?_,u,gp,?_⟩
  · intro e he i hi
    exact graph_line (u _ he e.a (.inl rfl)) (u _ he e.b (.inr (.inl rfl)))
      (u _ he i hi) (ne _ he)
  · intro e he f hf b
    obtain ⟨i,m,q⟩:=g.apart _ he _ hf b
    exact ⟨i,m,fun v=>q (orient_tilt _ _ _ _ _ _ v)⟩
  · intro i hi j hj b
    refine Nat.le_trans ?_ (r.th i hi j hj b)
    rw [pop_filter,pop_filter]
    apply List.Nodup.length_le_of_subset (g.nv.filter _)
    intro p hp
    obtain ⟨a₁,a₂⟩:=List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨a₁,decide_eq_true (orient_tilt _ _ _ _ _ _
      (of_decide_eq_true a₂))⟩
  intro i hi
  have h:=r.bx _ hi
  have w:=small _ hi
  unfold Box at *
  unfold tilt;grind

end
end Array101.Glass

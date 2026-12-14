import ApertureAngle101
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

def slide (x z:V→K) (h:K) (i:V):=z i+h*x i

def Safe (s:List V) (x y z:V→K) :=
  (∀p∈s,∀q∈s,z p=z q → x p=x q) ∧
  ∀p∈s,∀q∈s,∀r∈s,orient3 (point z y p) (point z y q) (point z y r)=0 →
    orient3 (point x y p) (point x y q) (point x y r)=0

theorem pos_inv (ep:0<h) : 0<h⁻¹:=by
  have eq:=Field.mul_inv_cancel (show h≠0 by grind)
  apply Classical.byContradiction
  intro _
  have:=OrderedRing.mul_le_mul_of_nonneg_left (show h⁻¹≤0 by grind) (show 0≤h by grind)
  grind

theorem pick_small (s:List V) (x y z:V→K) (ep:0<ε) :
    ∃h:K, 0<h ∧ h<ε ∧ Safe s x y (slide x z h):=by
  obtain ⟨b,gb⟩:=Foil.preserve (Abel.box s s) (fun e=>x e.1-x e.2) (fun e=>z e.1-z e.2)
  let O:=fun u:V→K=>fun e:V×V×V=>orient3 (point u y e.1) (point u y e.2.1) (point u y e.2.2)
  obtain ⟨c,gc⟩:=Foil.preserve (Abel.box s (Abel.box s s)) (O x) (O z)
  let r:=(if 0<b then b else 0)+(if 0<c then c else 0)+ε⁻¹+1
  have pos:=pos_inv ep
  have b':b<r:=by unfold r;grind
  have c':c<r:=by unfold r;grind
  have j:0<r ∧ 0<r⁻¹ ∧ r⁻¹<ε:=by
    have v:ε⁻¹<r:=by unfold r;grind
    have rp:0<r:=by grind
    have ri:=pos_inv rp
    have w:=OrderedRing.mul_lt_mul_of_pos_right v ep
    have z:=OrderedRing.mul_lt_mul_of_pos_right (show 1<r*ε by grind) ri
    rw [show r*ε*r⁻¹=ε by grind,Semiring.one_mul] at z
    exact ⟨rp,ri,z⟩
  refine ⟨r⁻¹,j.2.1,j.2.2,?_,?_⟩
  · intro a ha d hd m
    have e: x a-x d+r*(z a-z d)=0:=by
      unfold slide at m
      have u:=congrArg (fun w:K=>r*w) m
      grind
    have := (gb _ b' (a,d) (Abel.mem_box.mpr ⟨ha,hd⟩) e).1
    change x a-x d=0 at this;grind
  intro a ha d hd f hf m
  have e:O x (a,d,f)+r*O z (a,d,f)=0:=by
    have c₁: O z (a,d,f)+r⁻¹*O x (a,d,f)=0:=by
      rw [←m]
      simp only [O,coord_expr,slide]
      grind
    have c₂ := Field.mul_inv_cancel (show r≠0 by grind)
    have u:=congrArg (fun w:K=>r*w) c₁
    simp only [Semiring.left_distrib,←Semiring.mul_assoc,c₂,Semiring.one_mul,
      Semiring.mul_zero] at u
    exact (Semiring.add_comm _ _).trans u
  exact (gc _ c' (a,d,f) (Abel.mem_box.mpr ⟨ha,Abel.mem_box.mpr ⟨hd,hf⟩⟩) e).1

end
end Array101.Wave

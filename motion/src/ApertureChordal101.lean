import ApertureTurning101
/- The weighted no-agreement bound in homogeneous coordinates, with signed coefficients. -/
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
open Net (dots Shines)
open Array101.Hol Array101.Hol.Physical
variable {s:List V} {x y:V→K} {Z:Quad V→K×K}
    {H R t a b c d u v w ε:K} {f₁ f₂ f₃:V→K}

variable {δ:K} {Q m:Nat}


def held (x f g h:V→K) (δ:K) (e:Quad V) :=
  h e.c≠0 ∧ Box (δ*Net.rad (h e.c)) (f e.a + g e.b - h e.c) ∧
    Box (δ*Net.rad (h e.c)) (x e.a*f e.a + x e.b*g e.b - x e.c*h e.c)

def uplift (h:V→K) := fun i=>if 0<h i then h i else 1
def negated (h:V→K) := fun i => -h i

theorem uplift_pos (h:V→K) : ∀i,0<uplift h i := by
  intro i
  unfold uplift
  split <;> grind

theorem held_flip (m:held x f₁ f₂ f₃ δ e) :
    held x (negated f₁) (negated f₂) (negated f₃) δ e := by
  have eq : Net.rad (-(f₃ e.c))=Net.rad (f₃ e.c) := by unfold Net.rad;grind
  unfold held negated
  rw [eq]
  unfold held Box at *
  grind

theorem chop_right {z:K} (h:1≤t) (b:Box c (z*t)) : Box c z := by
  unfold Box at *
  by_cases y:0≤z
  · have := OrderedRing.mul_le_mul_of_nonneg_left h y
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤ -z by grind)
  grind

theorem tame_row (h:Well s W x y Z R) (m:e∈W)
    (z:held x f₁ f₂ f₃ δ e) (p:0<f₃ e.c)
    (eq:δ*(R+1)=ε) :
    calibrated x (uplift f₃) (negated f₁) f₂ ε e := by
  obtain ⟨h₁,h₂,_⟩:=h.graph.g.vertices _ m
  have gap:x e.a+1≤x e.b := (h.gap _ m _ m).1
  have ne : e.a≠e.b := by grind
  have pos:uplift f₃ e.c=f₃ e.c:=if_pos p
  have s:=report_mul (i:=e.a) h.gap m (uplift f₃)
  have u:=report_mul (i:=e.b) h.gap m (uplift f₃)
  change report dots x (uplift f₃) e.a e * (x e.b-x e.a)=
    uplift f₃ e.c*(x e.c-x (if e.a=e.a then e.b else e.a)) at s
  change report dots x (uplift f₃) e.b e * (x e.b-x e.a)=
    uplift f₃ e.c*(x e.c-x (if e.a=e.b then e.b else e.a)) at u
  rw [pos,if_pos rfl] at s
  rw [pos,if_neg ne] at u
  obtain ⟨_,v,w⟩:=z
  have mag : Net.rad (f₃ e.c)=f₃ e.c := by unfold Net.rad;grind
  rw [mag] at v w
  have r:=(h.box _ h₂).prod v
  have t:=(h.box _ h₁).prod v
  have y:=congrArg (fun a=>a*f₃ e.c) eq
  unfold calibrated negated
  rw [pos]
  constructor
  · apply chop_right (show 1≤x e.b-x e.a by grind)
    unfold Box at r w ⊢
    grind
  apply chop_right (show 1≤x e.b-x e.a by grind)
  unfold Box at t w ⊢
  grind

def Forbid (V K:Type) [Field K] [LE K] [LT K] (k D Q:Nat) :=
  ∃m:Nat,0<m ∧ ∀R:K,1≤R→∃δ:K,0<δ∧
    ∀{s:List V} {W:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
      m≤s.length → s.length*s.length≤D*W.length → Well s W x y Z R →
      ∀f g h:V→K,Q*count W (fun e=>held x f g h δ (roll k e))≤W.length

theorem straight (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K) (hd:0<D) (hq:0<Q) :
    Forbid V K 0 D Q := by
  obtain ⟨m,u,t⟩:=cg.weighted bar cp D (2*Q) hd (by omega)
  refine ⟨m,u,?_⟩
  intro R r
  obtain ⟨ε,p,ap⟩:=t R (by grind)
  obtain ⟨δ,j,eq⟩:=scale_down (w:=R+1) (by grind) p
  refine ⟨δ,j,?_⟩
  intro s W x y Z sn sz l f g h
  have use (f g h:V→K) :=
    ap sn sz l.graph l.thin l.shines l.gap l.box (uplift h) (negated f) g (uplift_pos _)
  have one:=use f g h
  have two:=use (negated f) (negated g) (negated h)
  have bnd : (part W (held x f g h δ)).length ≤
      (part W (calibrated x (uplift h) (negated f) g ε)).length+
      (part W (calibrated x (uplift (negated h)) (negated (negated f)) (negated g) ε)).length := by
    apply Radar.count_union
    intro e m v
    by_cases b:0<h e.c
    · exact .inl (tame_row l m v b eq)
    have := v.1
    exact .inr (tame_row l m (held_flip v) (by unfold negated;grind) eq)
  have b:=Nat.mul_le_mul_left (2*Q) bnd
  rw [Nat.mul_add] at b
  have y:=Nat.le_trans b (Nat.add_le_add one two)
  rw [Nat.mul_assoc] at y
  change Q*(part W (held x f g h δ)).length≤_
  omega
end
end Aperture101.Meridian

import WaveLatch101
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

variable {Jj:List (Quad V)}
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Lift.restrict (l:Lift t x z S T) (sub:List.Sublist (α:=Quad V) Jj t):
    Lift Jj x z S T:=fun _ he=>l _ (sub.subset he)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Beam.restrict (u:Beam t z S o C) (sub:List.Sublist (α:=Quad V) Jj t):
    Beam Jj z S o C:=fun _ he=>u _ (sub.subset he)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Lift.slide (l:Lift t x z S T) (h v:K) :
    Lift t x (Wave.slide x (fun i=>h*z i) v) (fun e=>h*S e+v) (fun e=>h*T e):=by
  intro e he i
  unfold Wave.slide
  dsimp
  rw [l _ he _];grind

theorem Lift.tower (l:Lift t x z S T) (gp:Gap dots t x) (h:∀e∈t,2≤S e):
    Net.Tower dots t z:=by
  intro e he
  obtain ⟨a,b,c⟩:=gp _ he _ he
  have v:=h e he
  have f (i j:Role) (hi:x (name i e)+1≤x (name j e)):
      z (name i e)+2≤z (name j e):=by
    have w:=OrderedRing.mul_le_mul_of_nonneg_left hi (show 0≤S e by grind)
    rw [l _ he i,l _ he j]
    grind
  exact ⟨f .A .B a,f .B .C b,f .C .D c⟩

def cap (R:K):=tall R*roof R+R

theorem Beam.narrow (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (g:0≤R) (m:roof R≤C*ρ) (h₀:∀e∈t,2≤h*S e ∧ h*S e≤roof R)
    (vp:0<v₀) (v₁:v₀≤1) (v₂:v₀*R≤ρ) (he:e∈t):
    Box (ρ+ρ) (slide x (fun i=>h*z i) v₀ (name o e)) ∧
    ∀i:Role,Box (cap R) (slide x (fun i=>h*z i) v₀ (name i e)):=by
  have sg:rad (h*S e)=h*S e:=by have:=h₀ e he;unfold rad;grind
  have sz:= (h₀ e he).2
  rw [←sg,mag_mul] at sz
  have ev:=OrderedRing.mul_le_mul_of_nonneg_left (show C*rad (z (name o e))≤rad (S e) by
    have:=u _ he;grind) (mag_nonneg h)
  have p:rad (h*z (name o e))≤ρ:=by
    rw [mag_mul]
    apply Classical.byContradiction
    intro hn
    have:=OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp hn) (show 0<C by grind)
    grind
  have small (i:Role):rad (v₀*x (name i e))≤v₀*R:=by
    rw [mag_mul,show rad v₀=v₀ by unfold rad;grind]
    exact OrderedRing.mul_le_mul_of_nonneg_left
      ((rad_box _ _).mpr (r.bx _ (designate r.gr i _ he))) (by grind)
  refine ⟨(rad_box _ _).mp ?_,?_⟩
  · refine Std.le_trans (rad_add _ _) ?_
    have:=small o;dsimp;grind
  intro i
  apply (rad_box _ _).mp
  refine Std.le_trans (rad_add _ _) ?_
  have ti:rad (h*z (name i e))≤tall R*roof R:=by
    rw [mag_mul]
    have k:=OrderedRing.mul_le_mul_of_nonneg_left (u.high r l c he i) (mag_nonneg h)
    have a:=OrderedRing.mul_le_mul_of_nonneg_left sz (show 0≤tall R by unfold tall;grind)
    grind
  have j:=OrderedRing.mul_le_mul_of_nonneg_right v₁ g
  have:=small i;dsimp;unfold cap;grind

theorem enter (r:Raw s t x y w R) (sf:Safe s x y z) (l:Lift t x z S T)
    (tall:∀e∈t,2≤S e) (hq:∀e∈t,∀i:Role,Box (N:K) (z (name i e))):
    ∃u:List V,u.Sublist s ∧ ∃F:List (Quad V),F.Sublist t ∧
      t.length≤Net.fee N*F.length ∧ ∃W:Quad V→K×K,Raw u F z y W (N:K):=by
  obtain ⟨L,sl,nd,sz,gap⟩:=(l.tower r.gp tall).align (A:=N) r.gr.nd (fun _ h=>
    ⟨hq _ h .A,hq _ h .B,hq _ h .C⟩)
  let F:=Hol.select t (fun e=>e∈L)
  have f:F.Sublist t:=List.filter_sublist
  have n:L.length≤F.length:=nd.length_le_of_subset (fun _ h=>Abel.selected.mpr ⟨sl h,h⟩)
  have gp:Gap dots F z:=fun _ he _ hf=>gap _ (select_in he).2 _ (select_in hf).2
  obtain ⟨u,su,W,r'⟩:=sf.crop (r.restrict f) (l.restrict f) gp (fun _ he=>hq _ (f.subset he))
  exact ⟨u,su,F,f,Nat.le_trans sz (Nat.mul_le_mul_left _ n),W,r'⟩

end
end Array101.Wave

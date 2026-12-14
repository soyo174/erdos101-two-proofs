import ApertureBeaconPanel101
import PaletteMajority101
/- A valuation-ring preorder, including zero. No archimedean inequality or completeness is used. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}

def Cheaper (O:K→Prop) (x y:K) : Prop := ∃r:K,O r ∧ x=y*r

structure Place (O:K→Prop) : Prop where
  zero:O 0
  one:O 1
  add:∀{u v},O u→O v→O (u+v)
  mul:∀{u v},O u→O v→O (u*v)
  total:∀r:K,O r ∨ O r⁻¹

def Native (O:K→Prop) (x:K) : Prop := x≠0 ∧ O x ∧ O x⁻¹

theorem Place.refl (v:Place O) (x:K) : Cheaper O x x := ⟨1,v.one,by grind⟩
theorem Place.least (v:Place O) (x:K) : Cheaper O 0 x := ⟨0,v.zero,by grind⟩

theorem Place.both (v:Place O) (x y:K) : Cheaper O x y ∨ Cheaper O y x := by
  by_cases hx : x=0
  · exact .inl (hx ▸ v.least y)
  by_cases hy : y=0
  · exact .inr (hy ▸ v.least x)
  rcases v.total (x*y⁻¹) with p|p
  · exact .inl ⟨_,p,by grind⟩
  · right
    refine ⟨_,p,?_⟩
    have h:x*y⁻¹≠0:=by grind
    have m:=Field.mul_inv_cancel h
    grind

theorem Cheaper.trans (a:Cheaper O x y) (v:Place O) (b:Cheaper O y z) :
    Cheaper O x z:=by
  obtain ⟨r,c,u⟩:=a
  obtain ⟨s,d,w⟩:=b
  exact ⟨_,v.mul c d,by grind⟩

theorem Cheaper.scale (a:Cheaper O x y) (w:K) : Cheaper O (w*x) (w*y):=by
  obtain ⟨r,c,u⟩:=a
  exact ⟨_,c,by grind⟩

theorem Cheaper.cancel (a:Cheaper O (w*x) (w*y)) (n:w≠0) : Cheaper O x y:=by
  obtain ⟨r,c,u⟩:=a
  exact ⟨_,c,by grind⟩

theorem Cheaper.small (a:Cheaper O x y) (v:Place O) (b:O z) : Cheaper O (z*x) y:=
  (show Cheaper O (z*x) x from ⟨_,b,by grind⟩).trans v a

theorem Cheaper.add (a:Cheaper O x z) (v:Place O) (b:Cheaper O y z) :
    Cheaper O (x+y) z:=by
  obtain ⟨r,c,u⟩:=a
  obtain ⟨s,d,w⟩:=b
  exact ⟨_,v.add c d,by grind⟩

theorem Place.peak (v:Place O) (f:V→K) (w:s≠[]) :
    ∃p∈s,∀q∈s,Cheaper O (f q) (f p):=by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases k:s=[]
    · subst s
      exact ⟨_,List.mem_cons_self,fun q h=>by
        have e:q=a:=by simpa using h
        exact e ▸ v.refl (f a)⟩
    obtain ⟨b,m,r⟩:=ih k
    rcases v.both (f a) (f b) with ab|ba
    · refine ⟨b,List.mem_cons_of_mem _ m,?_⟩
      intro q h
      rcases List.mem_cons.mp h with rfl|z
      · exact ab
      exact r q z
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro q h
      rcases List.mem_cons.mp h with rfl|z
      · exact v.refl _
      exact (r q z).trans v ba

theorem Place.price (v:Place O) (b:∀q∈u, O (L q p)) (h:∀q∈u, Cheaper O (f q) x) :
    Cheaper O (value u L f p) x:=by
  induction u with
  | nil => exact v.least _
  | cons a l ih =>
    rw [value_cons]
    exact ((h _ List.mem_cons_self).small v (b _ List.mem_cons_self)).add v
      (ih (fun i m=>b i (List.mem_cons_of_mem _ m)) (fun i m=>h i (List.mem_cons_of_mem _ m)))

end Beacon
end
end Aperture101.Motion

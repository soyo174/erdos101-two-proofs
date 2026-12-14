import ApertureProfile101
/- Overlapping metric charts, chosen at every scale simultaneously. -/
namespace Aperture101.Horizon
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}

variable {A N L : Nat} {Tag : Type} {aa bb cc : V→Tag} {l : List V}

open Burst Radar
variable {B D k J G : Nat} {U : Nat→List (Quad V)} {W : List (Quad V)}

def runs (s : List V) (W : List (Quad V)) (A D : Nat) (z : Quad V) (k : Nat) :=
  z∈W ∧ 4≤k ∧ radius A D*k≤s.length

structure Atlas (s : List V) (t W : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (A D : Nat) (u : Quad V→Nat→List V) (F : Quad V→Nat→List (Quad V)) : Prop where
  arena : Arena s t x y Z A (8*D)
  thin : ThinLines s (point x y)
  sub : W.Sublist t
  dense : s.length*s.length≤4*D*W.length
  clean : ∀z∈W,good s t x y Z (8*D) z
  rich : ∀ z k, runs s W A D z k →
    Patch s t W x y Z A D k z (u z k) (F z k) ∧
      Profile (u z k) (F z k) x y Z (limitSize A D) k z
  nest : ∀ z k f n, runs s W A D z k → runs s W A D f n →
    dist s x y Z f z + roof A D*k ≤ n → u z k ⊆ u f n ∧ F z k ⊆ F f n

theorem Board.atlas (h : Board s t x y Z A D J U) (cp : Supremum K) :
    ∃ u F, Atlas s t (U 0) x y Z A D u F := by
  have all (w : Quad V×Nat) :
      ∃r : List V×List (Quad V), runs s (U 0) A D w.1 w.2 →
        Sleeve s t x y Z A D J U w.2 w.1 r.1 r.2 := by
    by_cases r : runs s (U 0) A D w.1 w.2
    · obtain ⟨u,F,p⟩ := h.sleeve r.2.1 r.1 r.2.2
      exact ⟨(u,F),fun _=>p⟩
    · exact ⟨([],[]),fun a=>(r a).elim⟩
  let S := fun w=>Classical.choose (all w)
  let u := fun z k=>(S (z,k)).1
  let F := fun z k=>(S (z,k)).2
  have get (z : Quad V) (k : Nat) (r : runs s (U 0) A D z k) :
      Sleeve s t x y Z A D J U k z (u z k) (F z k) := Classical.choose_spec (all (z,k)) r
  exact ⟨u,F,h.arena,h.thin,h.ins (Nat.zero_le _),h.dense,
    fun z hz=>h.centers z (h.track.subs (Nat.zero_le _) (Nat.le_refl _) hz),
    fun z k a=>⟨(get z k a).patch,h.profile cp a.1 a.2.1 (get z k a)⟩,
    fun z k f n a b=>h.nested (get z k a) (get f n b) (by have := a.2.1;omega)⟩

theorem from_inputs {E : Type} (cp : Supremum K) (h : Inputs V E K) :
    ∃D A:Nat,0<D ∧ 0<A ∧ ∀ m:Nat,
      ∃ s t W x y Z u F, m≤s.length ∧ Atlas (K:=K) (V:=V) s t W x y Z A D u F := by
  obtain ⟨D,A,d,a,step⟩ := Net.infinitely_many h
  refine ⟨D,A,d,a,?_⟩
  intro m
  obtain ⟨s,t,x,y,Z,ms,big,g,thin,sh,sep,box⟩ := step (m+origin D)
  obtain ⟨J,U,b⟩ := prepare g thin sh sep box d a (by omega) (by simpa [Nat.pow_two] using big)
  obtain ⟨u,F,p⟩ := b.atlas cp
  exact ⟨s,t,U 0,x,y,Z,u,F,by omega,p⟩

end
end Aperture101.Horizon

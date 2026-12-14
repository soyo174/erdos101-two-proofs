import PaletteClash101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
open ProbabilityTheory Mom101.Escape.Jet Rect101
open Burst.Meter (Band Gauge Concentrates facade leadIn spoke combined Oblique Checkpoint
  anchored Dispersion Remote)
open Ridge.Compression (Mode)
open Array101.Wave (Strong)
noncomputable section
set_option maxHeartbeats 1000000
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {x y : C(L,ℝ)} {d m : ℕ}
  [CompactSpace L] {U V' : C(L,ℝ)} {Z : Fin m → C(L,ℝ)}
  {B : ℕ → V → Fin m → ℝ} {wave : ℕ → Mode V ℝ}


open Ridge.Hull (Size)
open Burst.Meter (strong_rate)
variable {Y₀:ℕ→V→ℝ} {W₀:ℕ→Quad V→ℝ×ℝ} {p:ℕ→ℝ}


/-- A compact block of observable names. Its coordinates have no
statistical assumptions. This works when there are no extra columns. -/
abbrev StripBound (r:ℝ):= ↥(Icc (-|r|) |r|)

def clipField (r z:ℝ) : StripBound r :=
  ⟨max (-|r|) (min |r| z),le_max_left _ _,max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩

theorem clipField_eq {r z:ℝ} (h:Box r z) : (clipField r z).val=z := by
  exact (max_eq_right (show -|r|≤min |r| z from
      le_min (neg_le_self (abs_nonneg _)) ((neg_le_neg (le_abs_self r)).trans h.1))).trans
    (min_eq_right (h.2.trans (le_abs_self r)))

abbrev Album (R d:ℝ) (C:Fin m→ℝ):=
  (StripBound R × StripBound (R+1)) ×
  ((StripBound d × StripBound d) × ((j:Fin m)→StripBound (C j)))

instance (R d:ℝ) (C:Fin m→ℝ) : Nonempty (Album R d C) :=
  ⟨((clipField R 0,clipField (R+1) 0),
     (clipField d 0,clipField d 0),fun j=>clipField (C j) 0)⟩

/-- The same ultrafilter, not a relabeling or a further subsequence,
passes all observables to the compact-space argument. -/
theorem album (rp:1≤R) (dp:0<d)
    (grow:∀N:ℕ,A.p (fun n=>N≤(ss n).length))
    (g:A.p (fun n=>Gauge (ss n) (tt n) (X n) (Y₀ n) (W₀ n) R (p n) (Y n) (W n)))
    (st:A.p (fun n=>Strong (ss n) (tt n) d))
    (cols:∀j,Foyer.Faint A ss tt X (fun n i=>B n i j))
    (bound:∃D:ℝ,0≤D ∧ A.p (fun n=>Size (ss n) (wave n) D)) :
    ∃ S:ℝ,∃ C:Fin m→ℝ,∃ f:ℕ→V→Album R S C,
    ∃ x y U V':C(Album R S C,ℝ), ∃Z:Fin m→C(Album R S C,ℝ),
    Nonempty (Panel A ss tt f X Y W x y R d (8*d)) ∧
    A.p (fun n=>∀i∈ss n,∀j,Z j (f n i)=B n i j) ∧
    A.p (fun n=>∀i∈ss n,U (f n i)=(wave n).u i ∧ V' (f n i)=(wave n).v i) := by
  obtain ⟨S,_,sw⟩:=bound
  choose C hc using fun j=>(cols j).1
  let f (n:ℕ) (i:V) : Album R S C :=
    ((clipField R (X n i),clipField (R+1) (Y n i)),
     (clipField S ((wave n).u i),clipField S ((wave n).v i)),
      fun j=>clipField (C j) (B n i j))
  let x:C(Album R S C,ℝ):=⟨fun a=>a.1.1.val,by fun_prop⟩
  let y:C(Album R S C,ℝ):=⟨fun a=>a.1.2.val,by fun_prop⟩
  let U:C(Album R S C,ℝ):=⟨fun a=>a.2.1.1.val,by fun_prop⟩
  let V':C(Album R S C,ℝ):=⟨fun a=>a.2.1.2.val,by fun_prop⟩
  let Z (j:Fin m):C(Album R S C,ℝ):=⟨fun a=>(a.2.2 j).val,by fun_prop⟩
  refine ⟨S,C,f,x,y,U,V',Z,⟨⟨Y₀,W₀,p,rp,dp,grow,g,st,?_,?_⟩⟩,?_,?_⟩
  · apply A.more (A.both g (A.both st (grow 2)))
    rintro n ⟨q,h,l⟩
    rw [pow_two]
    exact strong_rate q.raw.gr.nv h l
  · apply A.more g
    exact fun _ q i h=>⟨clipField_eq (q.raw.bx i h),clipField_eq (q.height i h)⟩
  · have all:=A.every (List.finRange m) (fun n j=>∀i∈ss n,Box (C j) (B n i j))
      (fun j _=>(hc j).2)
    apply A.more all
    exact fun _ h i l j=>clipField_eq (h j (List.mem_finRange _) i l)
  · apply A.more sw
    exact fun _ h i l=>⟨clipField_eq (h i l).1,clipField_eq (h i l).2⟩

theorem dispersion_of_impulse (hi:Impulse V) : Dispersion V ℝ := by
  intro m α ss tt X Y Y₀ W W₀ p Z R η d rp dp ep grow g st cols check
  constructor
  · let flat:ℕ→Mode V ℝ:=fun _=>⟨fun _=>0,fun _=>0⟩
    have small:α.p (fun n=>Size (ss n) (flat n) 0):=by
      apply α.more g
      exact fun _ _ _ _=>by simp [Box,flat]
    obtain ⟨S,C,f,x,y,U,V',B,⟨q⟩,be,_⟩:=album rp dp grow g st cols (wave:=flat)
      ⟨0,le_rfl,small⟩
    exact q.static_clash hi be cols ep check
  intro wave near remote
  obtain ⟨S,C,f,x,y,U,V',B,⟨q⟩,be,attrs⟩:=album rp dp grow g st cols (wave:=wave) near.1
  exact q.moving_clash hi be cols ep check attrs near remote
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.album
#print axioms Aperture101.Motion.Nimbus.dispersion_of_impulse
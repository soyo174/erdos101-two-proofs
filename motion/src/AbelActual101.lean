import Geometry101
import AbelExclude101

/-! Real chart endpoint. Rebuild ApertureBridge101 and ApertureLabels101
using the actual Geometry101 import in lieu of each verification excerpt.
The group G : Type in NoCode may vary with the input. -/
namespace Array101.Abel
noncomputable section
open Classical CapChart101 CapVal101 CapViewAD101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop doubleZero)
open CapBall101 (convert)
open Aperture101.Net (dots)
open CapCub101 (Pt Form C Patch)
open CapNoAdd101 (Data points)
set_option maxHeartbeats 1400000

theorem listCount {X : Type} [Fintype X] (P : X → Prop) :
    Hol.count (Finset.univ : Finset X).toList P = (Finset.univ.filter P).card := by
  let v := Finset.univ.toList.filter (fun x : X => decide (P x))
  have h : v.toFinset = Finset.univ.filter P := by
    ext i
    simp [v]
  exact (List.toFinset_card_of_nodup
    (show v.Nodup from List.filter_sublist.nodup (Finset.nodup_toList _))).symm.trans
      (congrArg Finset.card h)

theorem realAlphabet : Alphabet := by
  intro d hd
  obtain ⟨I,fi,H⟩ := CapHJ101.densityHJ (Letter 39) (1/(d:ℝ)) (by positivity)
  refine ⟨⟨I,Finset.univ.toList,fun i => by simp,Finset.univ.toList,?_,
    Finset.univ.toList,?_⟩⟩
  · simpa only [Finset.length_toList,Finset.card_univ] using
      (Fintype.card_pos (α := I → Letter 39))
  intro P h
  rw [Finset.length_toList,Finset.card_univ,listCount] at h
  obtain ⟨l,hl⟩ := H P ((CapHJGrid101.scale P d hd).mpr h)
  exact ⟨l.idxFun,by simp,l.proper,hl⟩

variable {V : Type} {s : List V} {l : List (Quad V)} {W : V → Pt} {role : V → Role}

theorem chartTile (H : Data s l W convert role)
    {X Y Z : Nat → V} (t : Tile l dots 40 X Y Z) :
    Patch (points s W) (W ∘ X) (W ∘ Y) (W ∘ Z) := by
  have A (i) (hi : i < 40) : ∃ e ∈ l, e.a = X i := by
    obtain ⟨e,h,eq,_⟩ := t.cells i 1 hi (by decide) (by omega) (by omega)
    exact ⟨e,h,eq⟩
  have B (i) (hi : i < 40) : ∃ e ∈ l, e.b = Y i := by
    obtain ⟨e,h,_,eq,_⟩ := t.cells 1 i (by decide) hi (by omega) (by omega)
    exact ⟨e,h,eq⟩
  have D (i) (hi : 1 ≤ i) (hi' : i ≤ 40) : ∃ e ∈ l, e.c = Z i := by
    obtain ⟨e,h,_,_,eq⟩ := t.cells (i-1) 1 (by omega) (by decide) (by omega) (by omega)
    rw [Nat.sub_add_cancel hi] at eq
    exact ⟨e,h,eq⟩
  have A' (i) (hi : i < 40) : X i ∈ s := by
    obtain ⟨e,h,eq⟩ := A i hi
    rw [←eq]; exact (H.h.g.vertices _ h).1
  have B' (i) (hi : i < 40) : Y i ∈ s := by
    obtain ⟨e,h,eq⟩ := B i hi
    rw [←eq]; exact (H.h.g.vertices _ h).2.1
  have D' (i) (hi : 1 ≤ i) (hi' : i ≤ 40) : Z i ∈ s := by
    obtain ⟨e,h,eq⟩ := D i hi hi'
    rw [←eq]; exact (H.h.g.vertices _ h).2.2.1
  have ix : Set.InjOn (W ∘ X) (Set.ofPred (fun i => i < 40)) :=
    fun i hi j hj h => t.xi i hi j hj
      (CapNoAdd101.inj H.h.g.points (A' _ hi) (A' _ hj) h)
  have iy : Set.InjOn (W ∘ Y) (Set.ofPred (fun i => i < 40)) :=
    fun i hi j hj h => t.yi i hi j hj
      (CapNoAdd101.inj H.h.g.points (B' _ hi) (B' _ hj) h)
  have iz : Set.InjOn (W ∘ Z) (Set.ofPred (fun i => 1 ≤ i ∧ i ≤ 40)) :=
    fun i hi j hj h => t.zi i hi.1 hi.2 j hj.1 hj.2
      (CapNoAdd101.inj H.h.g.points (D' _ hi.1 hi.2) (D' _ hj.1 hj.2) h)
  have showRows := H.display
  refine ⟨showRows.geo,showRows.few,ix,iy,iz,?_⟩
  intro i j k hi hj hk hk' eq
  subst k
  obtain ⟨e,h,a,b,c⟩ := t.cells i j hi hj hk hk'
  change e.a = X i at a
  change e.b = Y j at b
  change e.c = Z (i+j) at c
  have hrow := showRows.line e (List.mem_toFinset.mpr h)
  dsimp only [convert] at hrow
  rw [a,b,c] at hrow
  obtain ⟨r,hr⟩ := hrow
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro u hu diff off
    obtain ⟨f,hf,hf'⟩ := A u hu
    exact diff (ix hu hi (by
      simpa only [Function.comp_apply,hf'] using (hr f (List.mem_toFinset.mpr hf)).1
        (by rw [hf']; exact off)))
  · intro u hu diff off
    obtain ⟨f,hf,hf'⟩ := B u hu
    exact diff (iy hu hj (by
      simpa only [Function.comp_apply,hf'] using (hr f (List.mem_toFinset.mpr hf)).2.1
        (by rw [hf']; exact off)))
  intro u hu hu' diff off
  obtain ⟨f,hf,hf'⟩ := D u hu hu'
  exact diff (iz ⟨hu,hu'⟩ ⟨hk,hk'⟩ (by
    simpa only [Function.comp_apply,hf'] using (hr f (List.mem_toFinset.mpr hf)).2.2
      (by rw [hf']; exact off)))

def ChartCubic (W : V → Pt) (R : V → Prop) :=
  ∃ p ∈ C, p ≠ 0 ∧ R = fun i => p (W i) = 0

theorem chartDraw (H : Data s l W convert role) : Produce l dots 40 (ChartCubic W) := by
  intro X Y Z t
  obtain ⟨p,hp,np,rows⟩ := (chartTile H t).through
  refine ⟨fun i => p (W i) = 0,⟨p,hp,np,rfl⟩,rows.1,rows.2.1,?_⟩
  intro X' Y' Z' t' side
  have k := chartTile H t'
  obtain ⟨q,hq,nq,g⟩ := k.through
  obtain ⟨v,rfl⟩ := k.recover hq nq g hp side
  refine ⟨fun i hi => ?_,fun j hj => ?_⟩
  · change (v • q) ((W ∘ X') i) = 0
    simp only [Pi.smul_apply, g.1 i hi, smul_zero]
  · change (v • q) ((W ∘ Y') j) = 0
    simp only [Pi.smul_apply, g.2.1 j hj, smul_zero]

theorem realSupplies (V : Type) : Supplies V ℝ := by
  intro D _hd
  obtain ⟨N,tail⟩ := CapCurveTail101.tail (ι:=V) (D+3) (by omega)
  refine ⟨N,?_⟩
  intro s l x y role big fr thin aligned
  let W := point x y
  have H : Data s l W convert role :=
    ⟨fr,thin,fun e he => ⟨CapBall101.convert_distinct (fr.g.properE _ he),fun _ t => t⟩,aligned⟩
  refine ⟨_,chartDraw H,?_⟩
  rintro R ⟨p,hp,np,rfl⟩
  obtain ⟨c,hc,hc'⟩ := CapNoAdd101.curve hp np
  have cap := tail s l W fr thin big.le 3 (by decide) (by omega) c hc
  simp only [hc'] at cap
  let R := fun i => p (W i) = 0
  have touch : pair l dots R ≤ pop l (doubleZero R) := by
    rw [pop_filter]
    exact Hol.count_mono (q:=doubleZero R) l (fun e he good => H.double he good)
  have f : pair l dots R ≤ s.length^2/(D+3)^5 := touch.trans cap
  have ht : D < (D+3)^5 := lt_of_lt_of_le (show D < D+3 by omega)
    (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _)
  have t : (D+3)^5 * pair l dots R ≤ s.length*s.length := by
    rw [←pow_two]
    exact (Nat.mul_le_mul_left _ f).trans (Nat.mul_div_le _ _)
  by_cases h : 0 < pair l dots R
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht h) t
  change D * pair l dots R < _
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt h),mul_zero]
  exact Nat.mul_pos (by omega) (by omega)

theorem realExclude (V : Type) : NoCode V ℝ :=
  exclude realAlphabet (realSupplies V)

end
end Array101.Abel

#print axioms Array101.Abel.realExclude

import ApertureFence101
/- Every countable union of fenced germ properties is avoided at every point of a full orbit. -/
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
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

theorem sanctuary (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) {S:K→Prop} (u:Trace.Base S)
    (g:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (L:Nat→GermTest V) (f:∀j,Fence A R (L j)) :
    ∃(z:Nat→Quad V) (a:List Key→K), A.p (fun n=>P n (z n)) ∧ Orbit A S R g p z a ∧
      ∀w j,¬L j (path R z w) := by
  obtain ⟨s,t,b⟩ := book_tests c bar cp g l (p:=2*p) (by omega) hd hb
  obtain ⟨T,q,v⟩ := catalog L f (p:=2*p) (by omega)
  let M := testAt (2*p) R g s
  obtain ⟨z,h⟩ := stream l p P (fun n j e=>M n j e ∨ T n j e) few
    (combine (T:=M) (fun j=>A.tails (b j)) q)
  obtain ⟨a,m,vis⟩ := h.track (S:=S) cp l
  have d : Dwindles a p := by
    refine ⟨fun j=>(s j).k,fun j=>⟨(t j).2.2,fun w d=>?_⟩⟩
    by_cases x:(s j).k ≤ quota p j*(echoes a .A w (s j).k).length
    · right
      apply Nat.lt_of_not_ge
      intro y
      have cost : quota p j ≤ quota (2*p) j := by rw [quota_twice];omega
      obtain ⟨n,ne,e⟩ := Ultra.exists_at (A.both (h.avoid w d)
        (h.lift_both m (s j).k _ (Nat.le_trans x (Nat.mul_le_mul_right _ cost))
          (Nat.le_trans y (Nat.mul_le_mul_right _ cost)) (t j).2.1))
      exact ne (.inl (.inr e))
    exact .inl (Nat.lt_of_not_ge x)
  have avoid (w:List Key) (i:Nat) : a w≠g i := by
    intro eq
    let j:=w.length+i
    have no := h.avoid w (k:=j) (Nat.le_add_right _ _)
    have x := m w _ (t j).1
    rw [eq] at x
    obtain ⟨n,ne,r⟩ := Ultra.exists_at (A.both no x)
    exact ne (.inl (.inl ⟨g i,List.mem_map.mpr ⟨i,List.mem_range.mpr
      (by unfold j;omega),rfl⟩,r⟩))
  refine ⟨z,a,h.retain,⟨h.active,A.more (h 0) (by rintro n ⟨_,_,_,_,w,_⟩;exact w),
    h.live,h.close,h.clear,resolved l h.active u,vis,
    fun w=>unchanged l h.active (h.live w) (h.close w),m,avoid,d,d.one hp⟩,?_⟩
  intro w j bad
  obtain ⟨n,e,b⟩ := Ultra.exists_at (A.both (h.avoid w (k:=w.length+j) (by omega))
    (v _ (h.live w) j (w.length+j) (by omega) bad))
  exact e (.inr b)

end
end Aperture101.Meridian

import PalmPlane101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Aperture101.Sundial
variable {a b c d e f δ ε : K}


variable {G : K → K}

theorem sign_near (cp : Supremum K) (h : Regular A G x) (p : G x ≠ 0) :
    ∃δ, 0<δ ∧ ∀ y, Box δ (y-x) → Sign (G y) (G x) := by
  apply Classical.byContradiction
  intro no
  have bad (n : Nat) : ∃y, Box (tiny K n) (y-x) ∧ ¬Sign (G y) (G x) :=
    Classical.byContradiction fun w => no ⟨_,tiny_pos K n,fun y q => Classical.byContradiction
      fun v => w ⟨y,q,v⟩⟩
  let u := fun n => choose (bad n)
  have w : Follows A u x := convergent (tiny_close A cp (fun n => (choose_spec (bad n)).1))
  obtain ⟨n,q⟩ := Ultra.exists_at (preserves (h u w) p)
  exact (choose_spec (bad n)).2 q

theorem between (cp : Supremum K) (h : ∀t, Regular A G t)
    (ab : a < b) (fa : G a < 0) (fb : 0 < G b) :
    ∃ t, Interior a b t ∧ G t=0 := by
  let S := fun t => Interval a b t ∧ G t ≤ 0
  obtain ⟨s,ub,lb⟩ := cp S ⟨a,⟨Std.le_refl _,Std.le_of_lt ab⟩,Std.le_of_lt fa⟩
    ⟨b,fun _ q => q.1.2⟩
  have bs := lb b (fun _ q => q.1.2)
  have sa := ub a ⟨⟨Std.le_refl _,Std.le_of_lt ab⟩,Std.le_of_lt fa⟩
  by_cases q : G s = 0
  · exact ⟨s,by unfold Interior;grind,q⟩
  obtain ⟨r,rp,g⟩ := sign_near cp (h s) q
  by_cases pos : 0 < G s
  · have e := lb (s-r) (by
      intro t w
      have j := ub t w
      apply Classical.byContradiction
      intro no
      have k := g t (by unfold Box;grind)
      have := w.2
      unfold Sign at k;grind)
    grind
  have b' : 0 < b-s := by grind
  obtain ⟨t,tp,tr,tb⟩ := small rp b'
  have k := g (s+t) (by unfold Box;grind)
  have e := ub (s+t) ⟨by unfold Interval;grind,by unfold Sign at k;grind⟩
  grind

theorem jump (cp : Supremum K) (h : ∀t, Regular A G t)
    (ab : a < b) (fb : ¬Sign (G a) (G b)) (p : G a ≠ 0) (q : G b ≠ 0) :
    ∃ t, Interior a b t ∧ G t=0 := by
  by_cases neg : G a < 0
  · exact between cp h ab neg (by unfold Sign at fb;grind)
  have s (t : K) : Regular A (fun t => 0-G t) t :=
    fun u m => (Follows.fixed A 0).sub (h _ u m)
  obtain ⟨t,m,w⟩ := between cp s ab (by grind) (by unfold Sign at fb;grind)
  exact ⟨t,m,by grind⟩

theorem Form.near (cp : Supremum K) {u : Axis → K} (ne : p.eval (scalar id) u ≠ 0) :
    ∃ δ, 0<δ ∧ ∀ v, Tube δ u v → Sign (p.eval (scalar id) v) (p.eval (scalar id) u) := by
  apply Classical.byContradiction
  intro no
  have bad (n : Nat) : ∃ v, Tube (tiny K n) u v ∧
      ¬Sign (p.eval (scalar id) v) (p.eval (scalar id) u) :=
    Classical.byContradiction fun w => no ⟨_,tiny_pos K n,fun v q => Classical.byContradiction
      fun h => w ⟨v,q,h⟩⟩
  let v := fun n => choose (bad n)
  have w (i : Axis) : Follows free (fun n => v n i) (u i) :=
    convergent (tiny_close free cp (fun n => (choose_spec (bad n)).1 i))
  obtain ⟨n,q⟩ := Ultra.exists_at (preserves (p.cont w) ne)
  exact (choose_spec (bad n)).2 q

def plug (u : Axis → K) (i : Axis) (t : K) (j : Axis) := if j=i then t else u j

variable {u v : Axis → K} {i : Axis}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Tube.cover (h : Tube δ u v) (q : Box δ (b-u i)) :
    Tube δ u (plug v i b) := by
  intro j
  by_cases w : j=i
  · subst j;simpa [plug] using q
  simp only [plug,if_neg w]
  exact h j

theorem Tube.move (h : Tube δ u v) (i : Axis) (t : K) (pd : 0<δ) :
    Tube δ (plug u i t) (plug v i t) := by
  intro j
  by_cases w : j=i
  · simp only [plug,if_pos w];unfold Box;grind
  simp only [plug,if_neg w]
  exact h j

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Form.stick (p : Form K) (u : Axis → K) (i : Axis) (t : K) :
    p.eval (scalar id) (plug u i t) - p.eval (scalar id) u =
      (t-u i)*p.step (scalar id) u (plug u i t) i := by
  rw [Form.cut]
  cases i <;> simp [plug] <;> grind

theorem Form.continuous (p : Form K) (u : Axis → K) (i : Axis) (x : K) :
    Regular A (fun t => p.eval (scalar id) (plug u i t)) x := by
  intro X m
  apply p.cont (a:=fun n => plug u i (X n))
  intro j
  by_cases q : j=i
  · simpa only [plug,if_pos q] using m
  simp only [plug,if_neg q]
  exact Follows.fixed _ _

theorem oscillate {s t w v : K} (hs : s= -δ*w) (ht : t=δ*v) (pd : 0<δ) (h : Sign w v) :
    s≠0 ∧ t≠0 ∧ ¬ Sign s t := by
  rcases h with ⟨i,j⟩|⟨i,j⟩
  · have := OrderedRing.mul_pos pd i
    have := OrderedRing.mul_pos pd j
    unfold Sign;grind
  have := OrderedRing.mul_pos pd (show 0< -w by grind)
  have := OrderedRing.mul_pos pd (show 0< -v by grind)
  unfold Sign;grind

theorem Form.around (cp : Supremum K) (h : Clear p u δ) (q : p.eval (scalar id) u=0)
    (i : Axis) (pd : 0<δ) :
    ∃ ε : K, 0<ε ∧ ε≤δ ∧ ∀ v, Tube ε u v →
      ∃ t, Interior (u i-δ) (u i+δ) t ∧ p.eval (scalar id) (plug v i t)=0 := by
  let l := u i-δ
  let r := u i+δ
  have sl := p.stick u i l
  have sr := p.stick u i r
  rw [q,show l-u i= -δ by unfold l;grind,show ∀w:K,w-0=w by intro;grind] at sl
  rw [q,show r-u i= δ by unfold r;grind,show ∀w:K,w-0=w by intro;grind] at sr
  have low := h i _ _ (Tube.self pd) ((Tube.self pd).cover
    (i:=i) (b:=l) (by unfold Box l;grind))
  have high := h i _ _ (Tube.self pd) ((Tube.self pd).cover
    (i:=i) (b:=r) (by unfold Box r;grind))
  obtain ⟨nl,nr,opp⟩ := oscillate sl sr pd (low.trans high)
  obtain ⟨a,pa,ga⟩ := Form.near cp nl
  obtain ⟨b,pb,gb⟩ := Form.near cp nr
  obtain ⟨w,pw,wa,wb⟩ := small pa pb
  obtain ⟨s,ps,sw,sd⟩ := small pw pd
  refine ⟨s,ps,sd,?_⟩
  intro v hv
  have lc := ga _ ((hv.widen (by grind)).move i l pa)
  have rc := gb _ ((hv.widen (by grind)).move i r pb)
  apply jump cp (A:=free) (p.continuous v i) (by grind) _ lc.ne rc.ne
  unfold Sign at *;grind

end
end Array101.Bend
#print axioms Array101.Bend.Form.around

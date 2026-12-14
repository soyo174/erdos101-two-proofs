import ApertureJury101
/- One common sparse scale sequence on the entire word orbit, omitting any prescribed countable set of ratios. -/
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

variable {g:Nat→K} {s:Nat→Rule K}

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quota_large (j:Nat) (hp:0<p) : j+1 ≤ quota p j := by
  have q : j+1≤2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  have m : 1≤16*p := by omega
  have a := Nat.mul_le_mul_right (2^j) m
  have b := Nat.mul_le_mul_left (16*p*2^j) (show 1≤16^j from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at a
  rw [Nat.mul_one] at b
  exact Nat.le_trans q (Nat.le_trans a b)

def Dwindles (a:List Key→K) (p:Nat) :=
  ∃k:Nat→Nat,∀j,j≤k j ∧ ∀w:List Key,w.length≤j→
    quota p j*(echoes a .A w (k j)).length < k j ∨
    quota p j*(echoes a .B w (k j)).length < k j

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Dwindles.one (d:Dwindles a p) (hp:0<p) (w:List Key) :
    ¬frequent a .A w ∨ ¬frequent a .B w := by
  by_cases f:frequent a .A w
  · right
    rintro ⟨b,y,t⟩
    obtain ⟨u,x,h⟩ := f
    obtain ⟨k,g⟩ := d
    let j:=x+y+u+b+w.length
    have q:= quota_large j hp
    have p0 := (g j).1
    rcases (g j).2 w (by unfold j;omega) with i|i
    · have v := Nat.le_trans (h (k j) (by unfold j at p0 ⊢;omega))
        (Nat.mul_le_mul_right _ (show u≤quota p j by unfold j at q;unfold j;omega))
      omega
    have v := Nat.le_trans (t (k j) (by unfold j at p0 ⊢;omega))
      (Nat.mul_le_mul_right _ (show b≤quota p j by unfold j at q;unfold j;omega))
    omega
  exact .inl f

omit [OrderedRing K] in
theorem avoid_constants (h:Pass A R P (testAt p R g s) p z)
    (t:Tracks A R z a) (ds:∀j,0<(s j).δ) (w:List Key) (i:Nat) :
    a w ≠ g i := by
  intro d
  let j:=w.length+i
  have no := h.avoid w (k:=j) (Nat.le_add_right _ _)
  have c := t w _ (ds j)
  rw [d] at c
  obtain ⟨n,ne,b⟩ := Ultra.exists_at (A.both no c)
  exact ne (.inl ⟨g i,List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold j;omega),rfl⟩,b⟩)

theorem dwindles (h:Pass A R P (testAt p R g s) p z)
    (t:Tracks A R z a) (es:∀j,0<(s j).ε) (ks:∀j,j≤(s j).k) :
    Dwindles a p := by
  refine ⟨fun j=>(s j).k,fun j=>⟨ks j,fun w b=>?_⟩⟩
  by_cases f: (s j).k≤quota p j*(echoes a .A w (s j).k).length
  · right
    apply Nat.lt_of_not_ge
    intro d
    obtain ⟨n,ne,x⟩ := Ultra.exists_at (A.both (h.avoid w b)
      (h.lift_both t (s j).k _ f d (es j)))
    exact ne (.inr x)
  exact .inl (Nat.lt_of_not_ge f)


structure Orbit (A:Ultra) (S:K→Prop) (R:Nat→Sheet V K B D)
    (g:Nat→K) (p:Nat) (z:Nat→Quad V) (a:List Key→K) : Prop where
  active : Active A R z
  stable : A.p (fun n=>Stable (R n) (budget D (2*p)) (z n))
  live : ∀w,Active A R (path R z w)
  close : ∀w,Close A R z (path R z w)
  clean : ∀w,A.p (fun n=>¬last (R n) (path R z w n))
  rank : Drift.Controls S (visible A S R z) (8192*Horizon.limitSize B D)
  stored : ∀w,visible A S R z (a w)
  common : ∀w,visible A S R z = visible A S R (path R z w)
  track : Tracks A R z a
  avoids : ∀w i,a w≠g i
  sparse : Dwindles a p
  one : ∀w,¬frequent a .A w ∨ ¬frequent a .B w

theorem chosen_orbit (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) {S:K→Prop} (u:Trace.Base S)
    (g:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length)) :
    ∃(z:Nat→Quad V) (a:List Key→K),A.p (fun n=>P n (z n)) ∧ Orbit A S R g p z a := by
  obtain ⟨s,t,b⟩ := book_tests c bar cp g l hp hd hb
  obtain ⟨z,h⟩ := stream l p P (testAt p R g s) few (fun j=>A.tails (b j))
  obtain ⟨a,m,g⟩ := h.track (S:=S) cp l
  have d := dwindles h m (fun j=>(t j).2.1) (fun j=>(t j).2.2)
  exact ⟨z,a,h.retain,h.active,A.more (h 0) (by rintro n ⟨_,_,_,_,w,_⟩;exact w),
    h.live,h.close,h.clear,resolved l h.active u,g,
    fun w=>unchanged l h.active (h.live w) (h.close w),m,
    avoid_constants h m (fun j=>(t j).1),d,d.one hp⟩


theorem from_inputs {E:Type} [Field E] (c:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (h:Net.Inputs V E K) :
    ∃D B:Nat,0<D ∧ 0<B ∧ ∃R:Nat→Sheet V K B D, Ready R ∧
    ∀(A:Ultra) (S:K→Prop),Trace.Base S → ∀(g:Nat→K) (p:Nat),0<p→
    ∀P:Nat→Quad V→Prop,
    A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length) →
    ∃(z:Nat→Quad V) (a:List Key→K), A.p (fun n=>P n (z n)) ∧ Orbit A S R g p z a := by
  obtain ⟨D,B,d,b,r,l⟩ := Germ.sequence cp h
  exact ⟨D,B,d,b,r,l,fun _ _ s g _ u _ x=>chosen_orbit c bar cp l d b s g u x⟩

end
end Aperture101.Meridian

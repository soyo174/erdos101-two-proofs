import ApertureGap101
/- Physical version. Copy all declared vertices into both roles in each bank.
Only two distinct abscissae on each line and distinct ordered line parameters
are needed to enforce role-pair uniqueness, regardless of bank permutations. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

def copies (s : List V) := s.map (fun i => (true,i)) ++ s.map (fun i => (false,i))

theorem unique_copies {s : List V} (nd : s.Nodup) : (copies s).Nodup := by
  unfold copies
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ nd),
    List.pairwise_map.mpr (List.Pairwise.imp ?_ nd), ?_⟩
  · intro i j ne eq; exact ne (Prod.mk.inj eq).2
  · intro i j ne eq; exact ne (Prod.mk.inj eq).2

  · exact fun _ e => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
                        intro _ h
                        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
                        simp


open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

variable {g a : E → F} {s : List V} {t : List E} {x y : V → F} {W : F}

def DistinctLines (t : List E) (g a : E → F) :=
  ∀ i ∈ t, ∀ j ∈ t, a i = a j → g i = g j → i = j

def Hit (x y : V → F) (g a : E → F) (e : E) (W : F) (i : V) :=
  Box W (x i) ∧ y i = g e*x i + a e

def DoubleHit (s : List V) (t : List E) (x y : V → F) (g a : E → F) (W : F) :=
  ∀ e ∈ t, ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j ∧ Hit x y g a e W i ∧ Hit x y g a e W j

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem DistinctLines.flip (d : DistinctLines t g a) : DistinctLines t a g :=
  fun _ i _ j k l => d _ i _ j l k

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem DistinctLines.meet (d : DistinctLines t g a) {e f : E} (he : e ∈ t) (hf : f ∈ t)
    {X Y : F} (ne : X ≠ Y) (px : g e*X + a e = g f*X + a f)
    (py : g e*Y + a e = g f*Y + a f) : e = f := by
  have step : (g e-g f)*(X-Y) = 0 := by grind
  have eq : g e = g f := by grind
  exact d _ he _ hf (by grind) eq

theorem DoubleHit.live (h : DoubleHit s t x y g a W) (d : DistinctLines t g a)
    (sn : s.Nodup) (s0 : V) : ∃ r : Bank (Bool × V) E, Live r (copies s) t ∧ Ink r t g a W := by
  have pick (e : E) : ∃ p : V × V, e ∈ t → p.1 ∈ s ∧ p.2 ∈ s ∧ x p.1 < x p.2 ∧
      Hit x y g a e W p.1 ∧ Hit x y g a e W p.2 := by
    by_cases he : e ∈ t
    · obtain ⟨i,hi,j,hj,n,li,lj⟩ := h _ he
      by_cases lt : x i < x j
      · exact ⟨(i,j), fun _ => ⟨hi,hj,lt,li,lj⟩⟩
      · exact ⟨(j,i), fun _ => ⟨hj,hi,by dsimp;grind,lj,li⟩⟩
    · exact ⟨(s0,s0), fun k => absurd k he⟩
  let p := fun e => (pick e).choose
  let bank : Bank (Bool × V) E := ⟨fun e => (true,(p e).1),fun e => (false,(p e).2),
    fun i => i.1 = true⟩
  refine ⟨bank, ⟨unique_copies sn,?_,?_⟩,fun i => x i.2,fun i => y i.2,?_⟩
  · intro e he
    obtain ⟨a1,a2,_⟩ := (pick _).choose_spec he
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,a1,rfl⟩),
           List.mem_append_right _ (List.mem_map.mpr ⟨_,a2,rfl⟩),rfl,Bool.false_ne_true⟩
  · intro e he f hf pu pv
    have A : (p e).1 = (p f).1 := (Prod.mk.inj pu).2
    have B : (p e).2 = (p f).2 := (Prod.mk.inj pv).2
    obtain ⟨_,_,L,P,Q⟩ := (pick _).choose_spec he
    obtain ⟨_,_,_,P',Q'⟩ := (pick _).choose_spec hf
    change x (p e).1 < x (p e).2 at L
    apply d.meet he hf (show x (p e).1 ≠ x (p e).2 by grind)
    · exact P.2.symm.trans (by rw [A]; exact P'.2)
    · exact Q.2.symm.trans (by rw [B]; exact Q'.2)
  · intro e he
    obtain ⟨_,_,L,P,Q⟩ := (pick _).choose_spec he
    refine ⟨L, ?_⟩
    intro i hit
    rcases hit with rfl|rfl
    · exact P
    · exact Q

theorem reciprocal_few (D : Nat) (hp : 0 < D) :
    ∃ R : Nat, ∀ {s : List V} {t : List E} {x y u v : V → F} {g a : E → F} {W : F},
      s.Nodup → t.Nodup → DoubleHit s t x y g a 1 → DoubleHit s t u v a g W →
      0 ≤ W → (((D*D:Nat):F)*5)*(((D*D:Nat):F)*5)*W < 1 → DistinctLines t g a →
      D*t.length ≤ 4*s.length*s.length + R := by
  obtain ⟨R,h⟩ := few (V:=Bool×V) (E:=E) D hp
  refine ⟨R,?_⟩
  intro s t x y u v g a W sn tn A B wp wt hq
  cases t with
  | nil => simp
  | cons e t =>
    obtain ⟨s0,_⟩ := A e (by simp)
    obtain ⟨r,lr,ir⟩ := A.live hq sn s0
    obtain ⟨w,lw,iw⟩ := B.live hq.flip sn s0
    have f := h r w _ _ _ (separating ir iw wp wt hq) ⟨lr,lw,tn⟩
    simp [copies] at f
    grind

def Far (d u : F) := d ≤ u ∨ u ≤ -d

def Seen (s : List V) (t : List E) (x y : V → F) (g a : E → F) (P : F → Prop) :=
  ∀ e ∈ t, ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j ∧
    (P (x i) ∧ y i = g e*x i + a e) ∧ (P (x j) ∧ y j = g e*x j + a e)

variable {p R T : F}

theorem zoom (rp : 0 < R) {z : F} (b : Box R z) : Box 1 (z/R) := by
  have c := Field.div_mul_cancel (x:=z) (show R ≠ 0 by grind)
  unfold Box at *
  constructor
  · apply Classical.byContradiction; intro no
    have h := OrderedRing.mul_lt_mul_of_pos_right (show z/R < -1 by grind) rp
    grind
  · apply Classical.byContradiction; intro no
    have h := OrderedRing.mul_lt_mul_of_pos_right (show 1 < z/R by grind) rp
    grind

theorem beyond (rp : 0 < R) (tp : 0 < T) {z : F} (b : Far (T*R) z) :
    z ≠ 0 ∧ Box (1/T) (R/z) := by
  have pp := OrderedRing.mul_pos tp rp
  unfold Far at b
  have ne : z ≠ 0 := by grind
  have c := Field.div_mul_cancel (x:=R) ne
  have d := Field.div_mul_cancel (x:=(1:F)) (show T ≠ 0 by grind)
  have bound : Box 1 (T*(R/z)) := by
    unfold Box
    have f (l : F) (hl : 1 < l) (h : l*z = T*R ∨ l*z = -(T*R)) : False := by
      rcases b with b|b
      · have := OrderedRing.mul_lt_mul_of_pos_right hl (show 0 < z by grind)
        grind
      · have := OrderedRing.mul_lt_mul_of_pos_right hl (show 0 < -z by grind)
        grind
    constructor
    · apply Classical.byContradiction; intro no
      exact f (-(T*(R/z))) (by grind) (.inr (by grind))
    · apply Classical.byContradiction; intro no
      exact f (T*(R/z)) (by grind) (.inl (by grind))
  unfold Box at *
  refine ⟨ne,?_,?_⟩
  · apply Classical.byContradiction; intro no
    have := OrderedRing.mul_lt_mul_of_pos_left (show R/z < -(1/T) by grind) tp
    grind
  · apply Classical.byContradiction; intro no
    have := OrderedRing.mul_lt_mul_of_pos_left (show 1/T < R/z by grind) tp
    grind

theorem Seen.near (h : Seen s t x y g a (fun z => Box R (z-p))) (rp : 0 < R) :
    DoubleHit s t (fun i => (x i-p)/R) y (fun i => g i*R) (fun i => g i*p+a i) 1 := by
  have id (i : V) := Field.div_mul_cancel (x:=x i-p) (show R ≠ 0 by grind)
  intro e he
  obtain ⟨i,hi,j,hj,ne,⟨u,v⟩,w,z⟩ := h _ he
  have c := id i
  have d := id j
  refine ⟨i,hi,j,hj,?_,⟨zoom rp u,?_⟩,zoom rp w,?_⟩ <;> grind

theorem Seen.far (h : Seen s t x y g a (fun z => Far (T*R) (z-p))) (rp : 0 < R)
    (tp : 0 < T) :
    DoubleHit s t (fun i => R/(x i-p)) (fun i => y i*(R/(x i-p)))
      (fun i => g i*p+a i) (fun i => g i*R) (1/T) := by
  intro e he
  obtain ⟨i,hi,j,hj,ne,⟨u,v⟩,w,z⟩ := h _ he
  obtain ⟨ni,bi⟩ := beyond rp tp u
  obtain ⟨nj,bj⟩ := beyond rp tp w
  have c := Field.div_mul_cancel (x:=R) ni
  have d := Field.div_mul_cancel (x:=R) nj
  refine ⟨i,hi,j,hj,?_,⟨bi,?_⟩,bj,?_⟩
  · intro eq
    have id : (R/(x i-p))*(x i-x j) = 0 := by grind
    have nz : R/(x i-p) ≠ 0 := by grind
    grind
  · grind
  · grind

/-- A quadratic supply is impossible in a chart with two labels at
distance ≤R from p and two at distance ≥T R unless T ≤ 25 D⁴. -/
theorem cluster_bound (D : Nat) (hp : 0 < D) :
    ∃ C : Nat, ∀ {s : List V} {t : List E} {x y : V → F} {g a : E → F} {p R T : F},
      s.Nodup → t.Nodup → Seen s t x y g a (fun z => Box R (z-p)) →
      Seen s t x y g a (fun z => Far (T*R) (z-p)) →
      0 < R → 0 < T → (((D*D:Nat):F)*5)*(((D*D:Nat):F)*5) < T → DistinctLines t g a →
      D*t.length ≤ 4*s.length*s.length + C := by
  obtain ⟨C,h⟩ := reciprocal_few (F:=F) (V:=V) (E:=E) D hp
  refine ⟨C,?_⟩
  intro s t x y g a p R T sn tn A B rp tp wt d
  have j := Field.div_mul_cancel (x:=(1:F)) (show T ≠ 0 by grind)
  have wp : 0 < 1/T := by
    apply Classical.byContradiction; intro no
    have := OrderedRing.mul_nonneg (show 0 ≤ -(1/T) by grind) (show 0 ≤ T by grind)
    grind
  have tu := OrderedRing.mul_lt_mul_of_pos_right wt wp
  refine h sn tn (A.near rp) (B.far rp tp) (by grind) (by grind) ?_
  intro e he f hf ec eq
  have slope : g e = g f := by
    have : (g e-g f)*R = 0 := by grind
    grind
  exact d _ he _ hf (by grind) slope

end
end Aperture101.Net

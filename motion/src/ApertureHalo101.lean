import ApertureCollision101
/- All four labels are controlled in every closed arrangement ball at a good center.
   Deleted marks may themselves lie in the ball. -/
namespace Aperture101.Burst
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

variable {A N L : Nat} {G : Type} {aa bb cc : V→G} {l : List V}


def Flash (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (e : Quad V) (L : Nat) (j : V) :=
  ∃f∈t, attends f j ∧ Radar.dist s x y Z e f≤L

def Face (s : List V) (t : List (Quad V)) (x y : V→K) (Z : Quad V→K×K)
    (e : Quad V) (L : Nat) (i j : V) :=
  Flash s t x y Z e L j ∧ 1≤rad (x j-x i)

def toll (A H : Nat) := 4*(H*price H (loops A 1))

theorem AtMark.side (h : AtMark s t x y Z (A:K) H e) (a : 0<A)
    (ei : attends e i) (L : Nat) :
    (part s (Face s t x y Z e L i)).length ≤ 2*(H*(price H (loops A 1)*L)) := by
  by_cases empty : part s (Face s t x y Z e L i)=[]
  · simp [empty]
  obtain ⟨j,hj,most⟩ := Radar.high empty (fun z=>rad (cross x y i z-(Z e).1))
  obtain ⟨_,⟨f,ft,fj,c⟩,b⟩ := mem.mp hj
  let r := rad (cross x y i j-(Z e).1)
  let side (σ : K) := fun w=>σ*(Z e).1≤σ*cross x y i w ∧
    σ*cross x y i w≤σ*(Z e).1+2*r
  have side_bound (σ : K) (sg : Sign σ) :
      (part s (side σ)).length ≤ H*(price H (loops A 1)*L) := by
    have ch := h.clean i ei σ sg (σ*(Z e).1+2*r)
    have q := h.reach a (N:=1) (by decide) ft ei fj sg (by grind)
    exact Nat.le_trans ch (Nat.mul_le_mul_left H
      (Nat.le_trans q (Nat.mul_le_mul_left _ c)))
  rw [Nat.two_mul]
  refine Nat.le_trans ?_ (Nat.add_le_add (side_bound 1 (.inl rfl)) (side_bound (-1) (.inr rfl)))
  apply Radar.count_union
  intro v vs good
  have lo := mag_nonneg (cross x y i j-(Z e).1)
  have hi := (rad_box _ _).mp (most v (mem.mpr ⟨vs,good⟩))
  unfold side r;unfold Box at hi;grind

theorem AtMark.halo (h : AtMark s t x y Z (A:K) H e) (a : 0<A) (L : Nat) :
    (part s (Flash s t x y Z e L)).length ≤ toll A H*L := by
  have bound : (part s (Flash s t x y Z e L)).length ≤
      (part s (Face s t x y Z e L e.a)).length+
      (part s (Face s t x y Z e L e.d)).length := by
    apply Radar.count_union
    intro i _ v
    have v' := v
    obtain ⟨f,ft,fi,_⟩ := v'
    have l := h.gaps ft
    have d : x f.a+1≤x e.d := by
      have y : x f.a+1≤x e.b := (h.gap _ ft _ h.mark).1
      have u := h.gaps h.mark;grind
    by_cases eq : i=f.a
    · exact .inr ⟨v,(rad_far _ _).mpr (.inr (by grind))⟩
    · exact .inl ⟨v,(rad_far _ _).mpr (.inl (by unfold attends at fi; grind))⟩
  have b := Nat.add_le_add (h.side a (.inl rfl) L)
    (h.side a (.inr (.inr (.inr rfl))) L)
  refine Nat.le_trans (Nat.le_trans bound b) ?_
  unfold toll;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem thin_down (h : ThinLines s (point x y)) (sl : l.Sublist s) :
    ThinLines l (point x y) := by
  intro i il j jl ne
  refine Nat.le_trans ?_ (h i (sl.subset il) j (sl.subset jl) ne)
  unfold CapAD101.pop
  rw [Harvest.mtick,Harvest.mtick]
  exact List.Sublist.length_le (List.Sublist.filter _ sl)


theorem AtMark.capture (h : AtMark s t x y Z (A:K) H e) (a : 0<A)
    (thin : ThinLines s (point x y))
    (pt : P.Sublist t) (qp : Q⊆P) (nd : Q.Nodup)
    (near : ∀f∈Q, Radar.dist s x y Z e f≤L) (size : 5*n*n≤Q.length) :
    ∃ (l : List V) (F : List (Quad V)), l.Sublist s ∧ F.Sublist P ∧
      FrameGraph l F (point x y) ∧ ThinLines l (point x y) ∧
      n≤l.length ∧ l.length≤toll A H*L ∧ 5*n*n≤F.length ∧
      ∀f∈F,∀g∈F, Radar.dist s x y Z f g≤2*L := by
  let l := part s (Flash s t x y Z e L)
  let F := part P (fun g=>g∈Q)
  have ls : l.Sublist s := List.filter_sublist
  have fp : F.Sublist P := List.filter_sublist
  have ft := fp.trans pt
  have end' (g : Quad V) (q : g∈Q) (j : V) (gj : attends g j) : j∈l := by
    have gt := pt.subset (qp q)
    exact mem.mpr ⟨incident_mem h.graph gt gj, g,gt,gj,near _ q⟩
  have core : Radar.Core Q l := fun _ q _ _ u _ _=>.inl (end' _ q _ u)
  have many := Radar.vertices h.graph h.shines h.gap
    (List.Subset.trans qp pt.subset) nd core size
  refine ⟨l,F,ls,fp,h.graph.restrict ls ft ?_,thin_down thin ls,
    Nat.le_trans many (List.Sublist.length_le List.filter_sublist),h.halo a L,
    Nat.le_trans size (nd.length_le_of_subset ?_),?_⟩
  · intro g gf
    have u := end' g (mem.mp gf).2
    exact ⟨u _ (.inl rfl),u _ (.inr (.inl rfl)),
      u _ (.inr (.inr (.inl rfl))),u _ (.inr (.inr (.inr rfl)))⟩
  · intro g gh
    exact mem.mpr ⟨qp gh,gh⟩
  · intro f ff g gf
    have u := near f (mem.mp ff).2
    have v := near g (mem.mp gf).2
    rw [Radar.flip] at u
    rw [Nat.two_mul]
    exact Nat.le_trans (Radar.triangle _ _ _ _ _ _ e) (Nat.add_le_add u v)

end
end Aperture101.Burst

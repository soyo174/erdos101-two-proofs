import ApertureAffine101
/- Limit code for a fixed finite list of incidences, including collapsed labels. -/
namespace Aperture101
open Lean.Grind Classical
attribute [local instance] Ring.intCast Semiring.natCast
universe u v w
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 700000

variable {V : Type v} {E : Type w} {r : Row V E} {s : List V} {t : List E} {R : K}

def ratio (r : Row V E) (x : V → K) (e : E) :=
  (x (r.C e) - x (r.A e))/(x (r.B e) - x (r.A e))

def Models (r : Row V E) (s : List V) (t : List E) (R : K) : Prop :=
  ∀ δ : K, 0 < δ → ∃ x y : V → K, Gap r t x ∧ (∀ i ∈ s, Box R (x i)) ∧
    Spread s x y ∧ Flat r t x y ∧
    ∀ e ∈ t, ∀ f ∈ t, Box δ (ratio r x e - ratio r x f)

inductive Slot (V : Type v)
  | X (i : V)
  | Y (i : V)
  | T
open Slot

def slots (s : List V) := Slot.T :: (s.map Slot.X ++ s.map Slot.Y)
def x₀ (g : Slot V → K) := fun i => g (X i)
def y₀ (g : Slot V → K) := fun i => g (Y i)
def pack (x y : V → K) (a : K) : Slot V → K
  | X i => x i
  | Y i => y i
  | T => a

def Normal (r : Row V E) (s : List V) (t : List E) (R : K) (o : E)
    (ε : K) (g : Slot V → K) : Prop :=
  (∀ i ∈ slots s, Box (2*R+1) (g i)) ∧
  Gap r t (x₀ g) ∧ Flat r t (x₀ g) (y₀ g) ∧
  g (Y (r.A o)) = 0 ∧ g (Y (r.B o)) = 0 ∧
  (∃ k ∈ s, g (Y k) = 1 ∨ g (Y k) = -1) ∧
  ∀ e ∈ t, Box ε ((g (X (r.C e)) - g (X (r.A e))) -
    g T*(g (X (r.B e)) - g (X (r.A e))))

theorem normalized (gr : Ground r s t) (ex : Models r s t R)
    {o : E} (ho : o ∈ t) (rp : 0 < R) (ε : K) (hp : 0 < ε) :
    ∃ g, Normal r s t R o ε g := by
  obtain ⟨δ,dp,de⟩ := scale_down (w:=2*R) (by grind) hp
  obtain ⟨x,y,gap,bx,sp,fl,rat⟩ := ex δ dp
  have gap' := (gap o ho o ho).1
  obtain ⟨z,fz,az,bz,nz,ez⟩ := rescale fl sp (show x (r.A o) ≠ x (r.B o) by grind)
  have db (e) (he : e ∈ t) : ratio r x e * (x (r.B e) - x (r.A e)) = x (r.C e)-x (r.A e) := by
    have := (gap e he e he).1
    exact Field.div_mul_cancel (by grind)
  have bb (i j : V) (hi : i ∈ s) (hj : j ∈ s) : Box (2*R) (x i - x j) := by
    have u := bx i hi
    have v := bx j hj
    unfold Box at *; grind
  have br : Box (2*R) (ratio r x o) := by
    have hi := bb _ _ (gr o ho).2.2.1 (gr o ho).1
    have hk := db o ho
    have lo := (gap o ho o ho).2.1
    have pos : 0 < ratio r x o := by
      apply Classical.byContradiction
      intro h
      have := OrderedRing.mul_le_mul_of_nonneg_right (a:=ratio r x o) (b:=0)
        (c:=x (r.B o) - x (r.A o)) (by grind) (by grind)
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left (a:=(1:K))
      (b:=x (r.B o) - x (r.A o)) (by grind) (Std.le_of_lt pos)
    unfold Box at *; grind
  refine ⟨pack x z (ratio r x o),?_,gap,fz,az,bz,ez,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i; exact br.widen (by grind)
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact (bx j hj).widen (by grind)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact (nz j hj).widen (by grind)
  · intro e he
    have p := (rat e he o ho).prod (bb _ _ (gr e he).2.1 (gr e he).1)
    have q := db e he
    dsimp only [pack]
    unfold Box at *; grind

theorem limit (cp : Supremum K) (gr : Ground r s t) (ex : Models r s t R)
    {o : E} (ho : o ∈ t) (rp : 0 < R) : CodeSheet r s t K := by
  have mono : ∀ ε δ : K, 0 < ε → ε ≤ δ → ∀ x,
      Normal r s t R o ε x → Normal r s t R o δ x := by
    intro ε δ _ ed x hx
    obtain ⟨b,g,f,x,y,u,q⟩ := hx
    exact ⟨b,g,f,x,y,u,fun e he => (q e he).widen ed⟩
  obtain ⟨a,ha⟩ := pin cp mono (normalized gr ex ho rp) (slots s) (2*R+1)
    (fun _ _ _ h => h.1)
  have mx (i : V) (hi : i ∈ s) : X i ∈ slots s := by
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi,rfl⟩))))
  have my (i : V) (hi : i ∈ s) : Y i ∈ slots s := by
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))))
  have mt : T ∈ slots s := by simp [slots]
  have cx (i : V) (hi : i ∈ s) := coord (a:=a) (mx i hi)
  have cy (i : V) (hi : i ∈ s) := coord (a:=a) (my i hi)
  have gc (i j : V) (hi : i ∈ s) (hj : j ∈ s)
      (u : ∀ x : V → K, Gap r t x → x i + 1 ≤ x j) :
      x₀ a i + 1 ≤ x₀ a j := by
    have lb := ha.le ((constant 1).sub ((cx j hj).sub (cx i hi))) (by
      intro ε hp x hx
      have hh := u _ hx.2.1
      unfold x₀ at hh; grind)
    unfold x₀; grind
  have gap : Gap r t (x₀ a) := by
    intro e he f hf
    obtain ⟨a1,b1,c1,_⟩ := gr e he
    obtain ⟨_,b2,c2,d2⟩ := gr f hf
    exact ⟨gc _ _ a1 b2 (fun _ g => (g e he f hf).1),
      gc _ _ b1 c2 (fun _ g => (g e he f hf).2.1),
      gc _ _ c1 d2 (fun _ g => (g e he f hf).2.2)⟩
  have co (e : E) (he : e ∈ t) (k : V) (hk : k ∈ s)
      (h : k = r.C e ∨ k = r.D e) : Cross (x₀ a) (y₀ a) (r.A e) (r.B e) k := by
    obtain ⟨m,n,_⟩ := gr e he
    refine ha.equal (((cy k hk).sub (cy _ m)).mul ((cx _ n).sub (cx _ m)))
      (((cx k hk).sub (cx _ m)).mul ((cy _ n).sub (cy _ m))) ?_
    intro ε ep x hx
    have h0 : Cross (x₀ x) (y₀ x) (r.A e) (r.B e) k := by
      rcases h with rfl|rfl
      · exact (hx.2.2.1 _ he).1
      · exact (hx.2.2.1 _ he).2
    unfold Cross x₀ y₀ at h0
    unfold Box; grind
  have fl : Flat r t (x₀ a) (y₀ a) := fun e he =>
    ⟨co e he _ (gr e he).2.2.1 (.inl rfl),co e he _ (gr e he).2.2.2 (.inr rfl)⟩
  have ai : a (Y (r.A o)) = 0 := ha.equal (cy _ (gr o ho).1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.1
    unfold Box; grind)
  have bj : a (Y (r.B o)) = 0 := ha.equal (cy _ (gr o ho).2.1) (constant 0) (by
    intro ε ep x hx
    have := hx.2.2.2.2.1
    unfold Box; grind)
  have sp : Spread s (x₀ a) (y₀ a) := by
    intro l
    apply Classical.byContradiction
    intro bad
    have all (i) (hi : i ∈ s) : a (Y i) = l.1 * a (X i) + l.2 := by
      apply Classical.byContradiction
      intro no
      exact bad ⟨i,hi,no⟩
    have nn := (gap o ho o ho).1
    unfold x₀ at nn
    have left := all _ (gr o ho).1
    have right := all _ (gr o ho).2.1
    have ze : l.1 * (a (X (r.A o)) - a (X (r.B o))) = 0 := by grind
    have nz : a (X (r.A o)) - a (X (r.B o)) ≠ 0 := by grind
    have z0 : l.1 = 0 := by grind
    have z1 : l.2 = 0 := by grind
    obtain ⟨ε,ep,e2⟩ := scale_down (w:=(2:K)) (by grind) OrderedRing.zero_lt_one
    obtain ⟨x,hx,close⟩ := ha ε ep
    obtain ⟨k,hk,huk⟩ := hx.2.2.2.2.2.1
    have bd := close _ (my k hk)
    have yy := all k hk
    unfold Box at bd; grind
  refine sheet gr gap sp fl (a T) ?_
  intro e he
  obtain ⟨m,n,k,_⟩ := gr e he
  exact ha.equal ((cx _ k).sub (cx _ m)) ((coord mt).mul ((cx _ n).sub (cx _ m)))
    (fun _ _ _ hx => hx.2.2.2.2.2.2 e he)

end Aperture101

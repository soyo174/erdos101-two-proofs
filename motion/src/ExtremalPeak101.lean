import ExtremalBase101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

def Reg (s : List V) (x : V → K) := (∀ i ∈ s, Box 1 (x i)) ∧ 1 ≤ mass s x

def Candidate (r : Row V E) (s : List V) (t : List E) (a : K) :=
  ∃ x : V → K, Reg s x ∧ a * mass s x ^ 3 ≤ score r t x ^ 2

theorem massCeil (h : ∀ i ∈ s, Box 1 (x i)) : mass s x ≤ (s.length:K) := by
  have z : (s.length:K) = tot s (fun _ => (1:K)) := by rw [const,Semiring.mul_one]
  rw [z]
  exact mono fun i hi => (punit (h i hi) 16).2

theorem flatReg (ne : s ≠ []) : Reg s (fun _ => (1:K)) := by
  constructor
  · intro i _; unfold Box; grind
  · cases s with
    | nil => contradiction
    | cons i s =>
      rw [mass,tc]
      have := posMass (K:=K) (s:=s) (x:=fun _ => 1)
      unfold mass at this; grind

theorem Candidate.bound (g : Ground r s t) (h : Candidate r s t a) : a ≤ (t.length:K)^2 := by
  obtain ⟨y,⟨b,n⟩,q⟩ := h
  have u := pmono posScore (scoreBound g b) 2
  by_cases ha : 0 ≤ a
  · have v := OrderedRing.mul_le_mul_of_nonneg_left (plift n 3) ha; grind
  have : 0 ≤ (t.length:K)^2 := OrderedRing.sq_nonneg
  grind

theorem maximizer (complete : Supremum K) (g : Ground r s t) (ne : s ≠ []) :
    ∃ (a : K) (x : V → K), Reg s x ∧ a * mass s x^3 = score r t x^2 ∧
    ∀ y : V → K, Reg s y → score r t y^2 ≤ a * mass s y^3 := by
  have cand : Candidate r s t (0:K) := by
    refine ⟨fun _ => 1, flatReg ne, ?_⟩
    rw [Semiring.zero_mul]
    exact OrderedRing.sq_nonneg
  obtain ⟨z,up,least⟩ := complete (Candidate r s t) ⟨_,cand⟩
    ⟨_,fun _ e => e.bound g⟩
  have maj : ∀ y : V → K, Reg s y → score r t y ^ 2 ≤ z * mass s y ^ 3 := by
    intro y hy
    have hp := plift hy.2 3
    let v := score r t y ^ 2 / mass s y ^ 3
    have eq : v * mass s y ^ 3 = score r t y ^ 2 :=
      Field.div_mul_cancel (by grind)
    rw [← eq]
    exact OrderedRing.mul_le_mul_of_nonneg_right (up v ⟨y,hy,by rw [eq]; grind⟩) (by grind)
  let P (ε : K) (y : V → K) := Reg s y ∧ z * mass s y ^ 3 - score r t y ^ 2 ≤ ε
  have cofinal : ∀ ε : K, 0 < ε → ∃ y, P ε y := by
    intro ε ep
    have k := massCeil (flatReg (K:=K) ne).1
    have kn := plift (Std.le_trans (flatReg (K:=K) ne).2 k) 3
    obtain ⟨δ,dp,de⟩ := scale_down (t:=ε) (w:=(s.length:K)^3) (by grind) ep
    have ex : ∃ b, Candidate r s t b ∧ z-δ < b := by
      apply byContradiction
      intro bad
      have := least (z-δ) (fun b hb => by grind)
      grind
    obtain ⟨b,⟨y,hy,eq⟩,bl⟩ := ex
    have lower := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt bl) (pnn (posMass (x:=y) (s:=s)) 3)
    have upper := OrderedRing.mul_le_mul_of_nonneg_left
      (pmono posMass (massCeil hy.1) 3) (Std.le_of_lt dp)
    exact ⟨y,hy,by grind⟩
  obtain ⟨y,hy⟩ := pin (P:=P) complete
    (fun _ _ _ ab y h => ⟨h.1,Std.le_trans h.2 ab⟩) cofinal s 1 (fun _ _ _ h => h.1.1)
  have ry : Reg s y := by
    constructor
    · intro i hi
      have u := hy.le ((coord hi).sub (Aperture101.constant 1))
        (fun _ hp _ h => by have := (h.1.1 i hi).2; grind)
      have v := hy.le ((Aperture101.constant (-1)).sub (coord hi))
        (fun _ hp _ h => by have := (h.1.1 i hi).1; grind)
      unfold Box; grind
    · have := hy.le ((Aperture101.constant 1).sub (smoothMass s))
        (fun _ hp _ h => by have := h.1.2; grind)
      grind
  have q := hy.le (((Aperture101.constant z).mul (smoothPow (smoothMass s) 3)).sub
    (smoothPow (smoothScore g) 2)) (fun _ _ _ h => h.2)
  have := maj y ry
  exact ⟨z,y,ry,by grind,maj⟩


theorem attained (s : List V) (x : V → K) :
    (∀ i ∈ s, x i = 0) ∨ ∃ i ∈ s, x i ≠ 0 ∧ ∀ j ∈ s, x j ^ 2 ≤ x i ^ 2 := by
  induction s with
  | nil => left; simp
  | cons i s ih =>
    simp only [List.forall_mem_cons]
    rcases ih with h | ⟨j,hj,nj,mj⟩
    · by_cases q : x i = 0
      · exact .inl ⟨q,h⟩
      · have := sqpos q
        exact .inr ⟨i,by simp,q,by grind,fun j hj => by rw [h _ hj]; grind⟩
    · by_cases q : x i ^ 2 ≤ x j ^ 2
      · exact .inr ⟨j,by simp [hj],nj,q,mj⟩
      · have := sqpos nj
        exact .inr ⟨i,by simp,by intro h; rw [h] at q; grind,by grind,fun k hk => by have := mj k hk; grind⟩

theorem normalize {i : V} (hi : i ∈ s) (ni : x i ≠ 0)
    (top : ∀ j ∈ s, x j ^ 2 ≤ x i ^ 2) :
    ∃ b : K, b ≠ 0 ∧ Reg s (fun j => b * x j) := by
  let b := 1 / x i
  have eq : b * x i = 1 := Field.div_mul_cancel ni
  have nb : b ≠ 0 := by grind
  refine ⟨b,nb,?_,?_⟩
  · intro j hj
    have k := OrderedRing.mul_le_mul_of_nonneg_left (top j hj) (Std.le_of_lt (sqpos nb))
    rw [← mulPow, ← mulPow, eq] at k
    unfold Box
    constructor
    · by_cases h : b * x j < -1
      · have := OrderedRing.mul_pos (show 0 < -1 - b*x j by grind)
          (show 0 < 1 - b*x j by grind); grind
      · grind
    · by_cases h : 1 < b*x j
      · have := OrderedRing.mul_pos (show 0 < b*x j - 1 by grind)
          (show 0 < b*x j + 1 by grind); grind
      · grind
  · have m := single (f:= fun j => (b * x j)^16) (fun j _ =>
      by have : 0 ≤ ((b*x j)^8)^2 := OrderedRing.sq_nonneg; grind) hi
    rw [eq] at m; unfold mass; grind

structure Peak (r : Row V E) (s : List V) (t : List E) (x : V → K) : Prop where
  hp : 0 < mass s x
  bp : 0 < score r t x
  cmp : ∀ y : V → K, score r t y ^ 2 * mass s x ^ 3 ≤ score r t x ^ 2 * mass s y ^ 3

theorem summit (complete : Supremum K) (g : Ground r s t) (ne : t ≠ []) :
    ∃ x : V → K, Peak r s t x := by
  have sn : s ≠ [] := by
    cases t with
    | nil => contradiction
    | cons e t => have := (g e (by simp)).1; grind
  obtain ⟨z,x,rx,eq,maj⟩ := maximizer complete g sn
  have hp : 0 < mass s x := by have := rx.2; grind
  have all : ∀ y : V → K, score r t y ^ 2 ≤ z * mass s y ^ 3 := by
    intro y
    rcases attained s y with h | ⟨i,hi,ni,top⟩
    · have a : mass s y = tot s (fun _ => 0) := same fun i hi => by rw [h _ hi]; grind
      have b : score r t y = tot t (fun _ => 0) := by
        apply same
        intro e he
        unfold four
        rw [h _ (g e he).1]
        grind
      rw [a,b,const,const]; grind
    · obtain ⟨b,nb,reg⟩ := normalize hi ni top
      have m := maj _ reg
      rw [scoreScale,massScale] at m
      apply mulDrop (ppos (sqpos nb) 24)
      grind
  have bp : 0 < score r t x := by
    have p : 0 < score r t (fun _ => (1:K)) := by
      cases t with
      | nil => contradiction
      | cons e t =>
        have h := posScore (x:=fun _ => (1:K)) (t:=t) (r:=r)
        rw [score,tc]; unfold score at h
        have a : four r (fun _ => (1:K)) e = 1 := by unfold four; grind
        rw [a]; grind
    have m := all (fun _ => 1)
    have zp : 0 < z := by
      by_cases h : z ≤ 0
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (pnn (posMass (s:=s) (x:=fun _ => (1:K))) 3)
        have := ppos p 2; grind
      · grind
    have cp := OrderedRing.mul_pos zp (ppos hp 3)
    have sp : 0 ≤ score r t x := posScore
    by_cases z0 : score r t x = 0
    · rw [eq,z0] at cp; grind
    · grind
  refine ⟨x,hp,bp,fun y => ?_⟩
  have := OrderedRing.mul_le_mul_of_nonneg_right (all y) (Std.le_of_lt (ppos hp 3))
  rw [←eq]; grind

#print axioms summit

end
end Array101.Law

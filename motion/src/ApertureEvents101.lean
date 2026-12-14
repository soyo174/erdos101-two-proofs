import ApertureInterior101
/- Countably many universal tests imposed simultaneously on bounded-word neighborhoods. -/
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

variable {p : Nat} {P : Quad V→Prop} {T : Nat→Quad V→Prop}

def fan (r : Sheet V K B D) (P:Quad V→Prop) : Nat→Quad V→Prop
  | 0 => P
  | m+1 => fun e=>P e ∨ regress r (fan r P m) e

omit [OrderedRing K] in
theorem fan_size (r : Sheet V K B D) (P:Quad V→Prop) (k:Nat) :
    (part r.W (fan r P k)).length ≤ 16^k*(part r.W P).length := by
  induction k with
  | zero => simp [fan]
  | succ k ih =>
    have a := Radar.count_union (p:=fan r P (k+1)) (q:=P)
      (w:=regress r (fan r P k)) r.W (fun _ _ h=>h)
    have g := Nat.le_trans a (Nat.add_le_add_left
      (Nat.le_trans (branches _ _) (Nat.mul_le_mul_left _ ih)) _)
    have h := Nat.mul_le_mul_right (part r.W P).length
      (show 1 ≤ 16^k from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h
    rw [Nat.pow_succ, Nat.mul_comm (16^k),Nat.mul_assoc]
    omega

omit [OrderedRing K] in
theorem fan_near (w:List Key) (len:w.length≤k) (h:¬fan r P k e) :
    ¬P (act r w e) := by
  induction w generalizing k e with
  | nil =>
    cases k with
    | zero => exact h
    | succ => exact fun a=>h (.inl a)
  | cons c w ih =>
    cases k with
    | zero => simp at len
    | succ k => exact ih (Nat.le_of_succ_le_succ len) (fun d=>h (.inr ⟨c,d⟩))

def quota (p k : Nat) := 16*p * 2^k * 16^k

def storm (r : Sheet V K B D) (T:Nat→Quad V→Prop) (n:Nat) (e:Quad V) :=
  ∃k,k<n ∧ fan r (T k) k e

omit [OrderedRing K] in
theorem storm_budget (r : Sheet V K B D) (p n:Nat) (T:Nat→Quad V→Prop)
    (h:∀k<n,quota p k*(part r.W (T k)).length ≤ r.W.length) :
    (8*p * 2^n)*(part r.W (storm r T n)).length + r.W.length ≤ 2^n*r.W.length := by
  induction n with
  | zero =>
    have v : storm r T 0=fun _=>False := by funext i;simp [storm]
    have nil : part r.W (fun _=>False)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi;exact (mem.mp hi).2
    simp [v,nil]
  | succ n ih =>
    have a := Radar.count_union (p:=storm r T (n+1)) (q:=storm r T n)
      (w:=fan r (T n) n) r.W (by
        rintro i _ ⟨k,hk,u⟩
        by_cases e:k=n
        · subst k; exact .inr u
        exact .inl ⟨k,by omega,u⟩)
    have g := Nat.mul_le_mul_left (16*p * 2^n) a
    have b := Nat.le_trans (Nat.mul_le_mul_left (16*p * 2^n) (fan_size r (T n) n))
      (by rw [←Nat.mul_assoc];exact h n (by omega))
    have q := ih (fun i m=>h i (by omega))
    rw [Nat.mul_add] at g
    have step : 8*p*2^(n+1)=16*p*2^n := by
      rw [Nat.pow_succ,Nat.mul_comm (2^n),←Nat.mul_assoc,Nat.mul_right_comm 8 p 2]
    rw [step,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc 2]
    have z (x:Nat) : 16*p*2^n*x=2*(8*p*2^n*x) := by
      rw [←Nat.mul_assoc 2,←Nat.mul_assoc 2,←Nat.mul_assoc 2]
    rw [z] at g -- first match
    rw [z (part r.W (storm r T n)).length] at g
    rw [z]
    omega


def pleasant (r : Sheet V K B D) (P:Quad V→Prop) (T:Nat→Quad V→Prop) (p m:Nat)
    (e:Quad V) :=
  P e ∧ Stable r (budget D (2*p)) e ∧ ¬brink r m e ∧ ¬storm r T m e

theorem safe_count (r : Sheet V K B D) (P:Quad V→Prop)
    (T:Nat→Quad V→Prop) (p n:Nat)
    (few:r.W.length≤p*(part r.W P).length)
    (h:∀k<n,quota p k*(part r.W (T k)).length ≤ r.W.length)
    (big:8*p*slip n*(4*D)≤r.s.length) (pos:0<r.s.length) :
    r.W.length ≤ 4*p * (part r.W (pleasant r P T p n)).length := by
  have b : 8*p*(part r.W (storm r T n)).length ≤ r.W.length := by
    have g := storm_budget r p n T h
    rw [Nat.mul_comm (8*p),Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) g)
      (Nat.pow_pos (by decide))
  have j : 8*p*(part r.W (brink r n)).length ≤ r.W.length := by
    suffices 8*p*(slip n*r.s.length)≤r.W.length from
      Nat.le_trans (Nat.mul_le_mul_left _ (ends_rare r n)) this
    have d := r.all.dense
    have pD : 0<4*D := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos pos pos) d)
    apply Nat.le_of_mul_le_mul_left _ pD
    rw [←Nat.mul_assoc (8*p),←Nat.mul_assoc (4*D),Nat.mul_comm (4*D)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ big) d
  let l := fun e=>P e ∧ Stable r (budget D (2*p)) e
  let t := fun e=>brink r n e ∨ storm r T n e
  have a := Radar.count_union (p:=l) (q:=pleasant r P T p n) (w:=t) r.W (by
    intro e _ g
    by_cases h:t e
    · exact .inr h
    exact .inl ⟨g.1,g.2,fun y=>h (.inl y),fun y=>h (.inr y)⟩)
  have s := Radar.count_union (p:=t) (q:=brink r n) (w:=storm r T n) r.W (fun _ _ h=>h)
  have v := Nat.le_trans (survive r P p few)
    (Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.add_le_add_left s _)))
  rw [Nat.mul_add,Nat.mul_add] at v
  simp only [Nat.mul_assoc] at v b j ⊢
  omega

end
end Aperture101.Meridian

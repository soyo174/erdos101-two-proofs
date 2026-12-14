import ApertureNear101
/- A pair of pivots witnesses a large family with two near and two far
labels, unless most closest pairs have a third label at comparable distance. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
variable {s : List V} {t u : List E} {x y : V → F} {g a : E → F} {q : Quad V}
variable {r : E → Quad V} {e : E} {p R T H : F} {D : Nat}

def Isolated (x : V → F) (T : F) (q : Quad V) :=
  (T+1)*q.size x ≤ rad (x q.R - x q.P)

theorem rad_box (a s : F) : rad a ≤ s ↔ Box s a := by
  unfold rad Box;grind

theorem rad_far (a s : F) : s ≤ rad a ↔ Far s a := by
  unfold rad Far;grind

theorem Chosen.endcap (h : Chosen s x y g a e q) (b : Between x p q) :
    ∃ i ∈ [q.P,q.Q], 0 < rad (x i-p) ∧ rad (x i-p) ≤ q.size x ∧
      rad (x q.P-p) ≤ rad (x i-p) ∧ rad (x q.Q-p) ≤ rad (x i-p) := by
  have z := h.pos
  unfold Between at b
  by_cases v : rad (x q.Q-p) ≤ rad (x q.P-p)
  · refine ⟨q.P,by simp,?_,?_,by grind,v⟩ <;> unfold Quad.size rad at * <;> grind
  · refine ⟨q.Q,by simp,?_,?_,by grind,by grind⟩ <;> unfold Quad.size rad at * <;> grind

theorem Chosen.remote (h : Chosen s x y g a e q) (b : Between x p q) (j : Isolated x T q) :
    ∃ i ∈ [q.R,q.U], T*q.size x ≤ rad (x i-p) ∧
      rad (x i-p) ≤ rad (x q.R-p) ∧ rad (x i-p) ≤ rad (x q.U-p) := by
  have z := h.near
  unfold Between at b
  unfold Isolated at j
  by_cases v : rad (x q.R-p) ≤ rad (x q.U-p)
  · refine ⟨q.R,by simp,?_,by grind,v⟩
    unfold Quad.size rad at *; grind
  · refine ⟨q.U,by simp,?_,by grind,by grind⟩
    unfold Quad.size rad at *; grind

structure Band (x : V → F) (p T : F) (q : Quad V) (i j : V) : Prop where
  pos : 0 < rad (x i-p)
  gap : T*rad (x i-p) ≤ rad (x j-p)
  p1 : rad (x q.P-p) ≤ rad (x i-p)
  q1 : rad (x q.Q-p) ≤ rad (x i-p)
  r1 : rad (x j-p) ≤ rad (x q.R-p)
  u1 : rad (x j-p) ≤ rad (x q.U-p)

theorem Chosen.pivots (h : Chosen s x y g a e q) (b : Between x p q) (j : Isolated x T q)
    (tp : 0 < T) :
    ∃ i ∈ q.list, ∃ k ∈ q.list, i ≠ k ∧ Band x p T q i k := by
  obtain ⟨i,hi,ip,iv,gp,gq⟩ := h.endcap b
  obtain ⟨k,hk,kv,gr,gu⟩ := h.remote b j
  have nd := h.nd
  have := OrderedRing.mul_le_mul_of_nonneg_left iv (show 0 ≤ T by grind)
  refine ⟨i,?_,k,?_,?_,ip,by grind,gp,gq,gr,gu⟩ <;> simp [Quad.list] at * <;> grind

theorem marked_pop (sp : 0 < s.length) (den : s.length*s.length ≤ D*t.length) :
    ∃ e, e ∈ t := by
  cases t with
  | nil =>
    have := Nat.mul_pos sp sp
    rw [List.length_nil,Nat.mul_zero] at den
    omega
  | cons e _ => exact ⟨e,by simp⟩

theorem Scene.two_banks (h : Scene s t x y g a r) (tp : 0 < T)
    (b : ∀ e ∈ t, Between x p (r e)) (j : ∀ e ∈ t, Isolated x T (r e))
    (den : s.length*s.length ≤ D*t.length) :
    ∃ (R : F) (u : List E), u ⊆ t ∧ u.Nodup ∧ s.length*s.length ≤ 2*D*D*u.length ∧
      0 < R ∧ Seen s u x y g a (fun z => Box R (z-p)) ∧
      Seen s u x y g a (fun z => Far (T*R) (z-p)) := by
  obtain ⟨A,B,links,hk⟩ := h.select (P:=fun e i l => Band x p T (r e) i l)
    (fun e he => (h.marks _ he).pivots (b _ he) (j _ he) tp)
  obtain ⟨i,_,high⟩ := links.interval h.sn h.tn h.sp den
    (fun u => T*rad (x u-p)) (fun u => rad (x u-p)) (fun _ he => (hk _ he).gap)
  let R := rad (x i-p)
  let P := fun e => T*rad (x (A e)-p) ≤ T*R ∧ T*R ≤ rad (x (B e)-p)
  have le (e : E) (e' : e ∈ part t P) : rad (x (A e)-p) ≤ R := by
    have k : T*rad (x (A e)-p) ≤ T*R := (mem.mp e').2.1
    apply Classical.byContradiction;intro no
    have := OrderedRing.mul_lt_mul_of_pos_left (show R < rad (x (A e)-p) by grind) tp
    grind
  have rp : 0 < R := by
    obtain ⟨e,he⟩ := marked_pop h.sp high
    have := le e he
    have := (hk _ (mem.mp he).1).pos
    grind
  refine ⟨R,part t P,sub t P,cell h.tn,high,rp,?_,?_⟩
  · intro e he
    have n := (mem.mp he).1
    have m := h.marks _ n
    have l : (r e).P ∈ (r e).list := by simp [Quad.list]
    have w : (r e).Q ∈ (r e).list := by simp [Quad.list]
    have p1 := (hk e n).p1
    have q1 := (hk e n).q1
    have e1 := le e he
    have w' := m.pos
    unfold Quad.size at w'
    exact ⟨_,(m.on _ l).1,_,(m.on _ w).1,by grind,
      ⟨(rad_box _ _).mp (by grind),(m.on _ l).2⟩,(rad_box _ _).mp (by grind),(m.on _ w).2⟩
  · intro e he
    obtain ⟨n,_,cap⟩ := mem.mp he
    have m := h.marks _ n
    have l : (r e).R ∈ (r e).list := by simp [Quad.list]
    have w : (r e).U ∈ (r e).list := by simp [Quad.list]
    have r1 := (hk e n).r1
    have u1 := (hk e n).u1
    have k : (r e).R ≠ (r e).U := by
      have := m.nd; simp [Quad.list] at this;grind
    exact ⟨_,(m.on _ l).1,_,(m.on _ w).1,m.distinct l w k,
      ⟨(rad_far _ _).mp (by grind),(m.on _ l).2⟩,(rad_far _ _).mp (by grind),(m.on _ w).2⟩

def loss (D : Nat) := 2*D*D
def steep (D : Nat) := ((D*D)*5)*((D*D)*5)+1

theorem loss.pos (hp : 0 < D) : 0 < loss D :=
  Nat.mul_pos (Nat.mul_pos (by decide) hp) hp

theorem steep.bounds (D : Nat) :
    0 < (steep D:F) ∧ (((D*D:Nat):F)*5)*(((D*D:Nat):F)*5) < (steep D:F) := by
  unfold steep
  have z : ((5:Nat):F) = 5 := by grind
  rw [Semiring.natCast_add,Semiring.natCast_one,Semiring.natCast_mul,Semiring.natCast_mul,z]
  have v : 0 ≤ (D:F) := by grind
  have u := OrderedRing.mul_nonneg v v
  have t := OrderedRing.mul_nonneg u u
  grind

theorem Chosen.close (h : Chosen s x y g a e q) (b : Between x p q)
    (z : ¬ Isolated x T q) : rad (x q.R-p) ≤ (T+2)*q.size x := by
  have := h.pos
  unfold Between at b
  unfold Isolated at z
  unfold rad Quad.size at *
  grind

theorem polar (D : Nat) (hp : 0 < D) :
    ∃ H N : Nat, 2 ≤ H ∧
    ∀ {s : List V} {t : List E} {x y : V → F} {g a : E → F} {r : E → Quad V},
    Scene s t x y g a r → N < s.length → s.length*s.length ≤ D*t.length →
    ∃ (p : F) (u : List E), u ⊆ t ∧ Scene s u x y g a r ∧
      s.length*s.length ≤ loss (2*D)*u.length ∧
      ∀ e ∈ u, Between x p (r e) ∧ rad (x (r e).R-p) ≤ (H:F)*(r e).size x := by
  let d := 5*loss (loss (2*D))
  have dp : 0 < d := Nat.mul_pos (by decide) (loss.pos (loss.pos (by omega)))
  obtain ⟨C,h⟩ := cluster_bound (F:=F) (V:=V) (E:=E) d dp
  let T := (steep d:F)
  refine ⟨steep d + 2,C,by omega,?_⟩
  intro s t x y g a r info big density
  let P := fun e => Isolated x T (r e)
  have balance' := balance t P
  have denom : s.length*s.length ≤ 2*D*(part t fun e => ¬ P e).length := by
    apply Classical.byContradiction; intro miss
    have more : s.length*s.length ≤ 2*D*(part t P).length := by
      have l := congrArg (D*·) balance'
      grind
    obtain ⟨p,w,wt,B,cap,keys⟩ := (info.crop P).pin more
    have far : ∀ e ∈ w, Isolated x T (r e) := fun _ e => (mem.mp (wt e)).2
    obtain ⟨tp,st⟩ := steep.bounds (F:=F) d
    obtain ⟨R,z,zw,zn,cap',rp,a1,a2⟩ := B.two_banks tp keys far cap
    have max' := h info.sn zn a1 a2 rp tp st (B.dl.sub zw)
    have f := Nat.mul_le_mul_left 5 cap'
    have pos : s.length ≤ s.length*s.length := Nat.le_mul_of_pos_right _ info.sp
    unfold d loss at max'
    grind
  obtain ⟨p,w,wt,B,cap,keys⟩ := (info.crop (fun e => ¬P e)).pin denom
  refine ⟨p,w,fun _ e => (mem.mp (wt e)).1,B,cap,fun e he => ⟨keys _ he,?_⟩⟩
  have z := (B.marks _ he).close (keys _ he) (show ¬Isolated x T (r e) from (mem.mp (wt he)).2)
  rw [Semiring.natCast_add]
  have c : ((2:Nat):F) = 2 := by grind
  rw [c]
  exact z

end
end Aperture101.Net

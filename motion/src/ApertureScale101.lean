import AperturePolar101
/- No dyadic sequence: pin a radius by two incidents at one anchor.
This is a second application of the same fan-counting lemma. -/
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

def Scene.Interior (x : V → F) (p H : F) (q : Quad V) :=
  Between x p q ∧ rad (x q.R-p) ≤ H*q.size x

def Caliber (x : V → F) (p H : F) (q : Quad V) (i : V) :=
  q.size x ≤ 2*rad (x i-p) ∧ rad (x i-p) ≤ H*q.size x

theorem Chosen.upper (h : Chosen s x y g a e q) (b : Scene.Interior x p H q) (hp : 1 ≤ H) :
    ∀ i ∈ [q.P,q.Q,q.R], rad (x i-p) ≤ H*q.size x := by
  have a' := OrderedRing.mul_le_mul_of_nonneg_right hp (show 0 ≤ q.size x from by have := h.pos;grind)
  obtain ⟨lo,u⟩ := b.1
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl
  · have m : rad (x q.P-p) ≤ q.size x := by unfold rad Quad.size;grind
    grind
  · have m : rad (x q.Q-p) ≤ q.size x := by unfold rad Quad.size;grind
    grind
  · exact b.2

theorem Chosen.anchor (h : Chosen s x y g a e q) (b : Scene.Interior x p H q) (hp : 1 ≤ H) :
    ∃ i ∈ q.list, ∃ j ∈ q.list, i ≠ j ∧ (Caliber x p H q i ∧ Caliber x p H q j) := by
  let P := fun i => q.size x ≤ 2*rad (x i-p)
  have pick {i j} (hi : i ∈ q.list) (hj : j ∈ q.list)
      (ne : i ≠ j) (miss : ¬ P i) : P j := by
    have := h.lower _ hi _ hj ne
    unfold P rad at *
    grind
  have close := h.upper b hp
  have nd := h.nd; simp [Quad.list] at nd
  have pi : q.P ∈ q.list := by simp [Quad.list]
  have qi : q.Q ∈ q.list := by simp [Quad.list]
  have ri : q.R ∈ q.list := by simp [Quad.list]
  by_cases lp : P q.P
  · by_cases lq : P q.Q
    · exact ⟨_,pi,_,qi,by grind,⟨lp,close _ (by simp)⟩,lq,close _ (by simp)⟩
    · exact ⟨_,pi,_,ri,by grind,⟨lp,close _ (by simp)⟩,pick qi ri (by grind) lq,close _ (by simp)⟩
  · exact ⟨_,qi,_,ri,by grind,⟨pick pi qi (by grind) lp,close _ (by simp)⟩,
      pick pi ri (by grind) lp,close _ (by simp)⟩

theorem relayed {L B d f H : F} (hp : 1 ≤ H) (dp : 0 < d)
    (ai : f ≤ 2*L) (ah : L ≤ H*f) (bi : f ≤ 2*B) (bh : B ≤ H*f)
    (ci : d ≤ 2*B) (ch : B ≤ H*d) :
    0 < L ∧ L ≤ 2*H*H*d ∧ d ≤ 4*H*L := by
  have h0 : 0 < H := by grind
  have hn : 0 ≤ H := by grind
  have x' := OrderedRing.mul_le_mul_of_nonneg_left bi hn
  have y' := OrderedRing.mul_le_mul_of_nonneg_left ai hn
  have z' := OrderedRing.mul_le_mul_of_nonneg_left ch hn
  have ht : 0 < f := by
    apply Classical.byContradiction; intro no
    have := OrderedRing.mul_nonneg hn (show 0 ≤ -f by grind)
    grind
  grind

theorem calibrate {L d H : F} (hp : 1 ≤ H)
    (bounds : 0 < L ∧ L ≤ 2*H*H*d ∧ d ≤ 4*H*L) :
    0 < L/(2*H*H) ∧ L/(2*H*H) ≤ d ∧ H*d ≤ (8*H*H*H*H)*(L/(2*H*H)) := by
  obtain ⟨lp,a',b'⟩ := bounds
  have hp' : 0 < H := by grind
  have ap : 0 < 2*H*H := OrderedRing.mul_pos (by grind) hp'
  have id := Field.div_mul_cancel (x:=L) (show 2*H*H ≠ 0 by grind)
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_nonneg (show 0 ≤ -(L/(2*H*H)) by grind)
      (show 0 ≤ 2*H*H by grind)
    grind
  · apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right (show d < L/(2*H*H) by grind) ap
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left b' (show 0 ≤ H by grind)
    have f : H*(4*H*L) = 8*H*H*H*H*(L/(2*H*H)) := by grind
    rw [← f]; exact this

def Focus (x : V → F) (p R J : F) (q : Quad V) :=
  R ≤ q.size x ∧ ∀ i ∈ [q.P,q.Q,q.R], rad (x i-p) ≤ J*R

theorem Scene.radius (h : Scene s t x y g a r) (hp : 1 ≤ H)
    (near : ∀ e ∈ t, Interior x p H (r e)) (den : s.length*s.length ≤ D*t.length) :
    ∃ (R : F) (u : List E), 0 < R ∧ u ⊆ t ∧ Scene s u x y g a r ∧
      s.length*s.length ≤ loss D*u.length ∧ ∀ e ∈ u, Focus x p R (8*H*H*H*H) (r e) := by
  obtain ⟨A,B,m,cal⟩ := h.select (P:=fun e i j =>
    Caliber x p H (r e) i ∧ Caliber x p H (r e) j)
    (fun e he => (h.marks _ he).anchor (near _ he) hp)
  let P := fun i e => ∃ f ∈ t, A f = i ∧ B f = B e
  obtain ⟨i,_,rate⟩ := m.dense h.sn h.tn h.sp den P
    (fun _ _ f hf k => .inl ⟨f,hf,rfl,k.symm⟩)
  let L := rad (x i-p)
  have relay (e : E) (he : e ∈ part t (P i)) :
      0 < L/(2*H*H) ∧ L/(2*H*H) ≤ (r e).size x ∧
        H*(r e).size x ≤ (8*H*H*H*H)*(L/(2*H*H)) := by
    obtain ⟨e',f,hf,ai,be⟩ := mem.mp he
    obtain ⟨af,bf⟩ := cal f hf
    rw [ai] at af; rw [be] at bf
    have bound := (cal _ e').2
    exact calibrate hp (relayed hp (h.marks e e').pos
      af.1 af.2 bf.1 bf.2 bound.1 bound.2)
  obtain ⟨e,he⟩ := marked_pop h.sp rate
  refine ⟨L/(2*H*H),part t (P i),(relay e he).1, sub t _,h.crop _,rate,?_⟩
  intro f hf
  have nn := (mem.mp hf).1
  obtain ⟨_,a1,a2⟩ := relay f hf
  refine ⟨a1,?_⟩
  intro j hj
  have := (h.marks _ nn).upper (near _ nn) hp _ hj
  grind

def Corridor (x : V → F) (J p R o : F) (q : Quad V) :=
  Focus x p R J q ∧ 0 ≤ o*(x q.U-p)

theorem Scene.side (h : Scene s t x y g a r) {J : F}
    (near : ∀ e ∈ t, Focus x p R J (r e)) (den : s.length*s.length ≤ D*t.length) :
    ∃ (o : F) (u : List E), (o=1 ∨ o= -1) ∧ u ⊆ t ∧ Scene s u x y g a r ∧
      s.length*s.length ≤ 2*D*u.length ∧ ∀ e ∈ u, Corridor x J p R o (r e) := by
  let P := fun e => p ≤ x (r e).U
  have c := congrArg (D*·) (balance t P)
  by_cases u : s.length*s.length ≤ 2*D*(part t P).length
  · refine ⟨1,_,.inl rfl,sub t _,h.crop _,u,?_⟩
    intro e he
    obtain ⟨u,v⟩ := mem.mp he
    exact ⟨near _ u, by unfold P at v;grind⟩
  · refine ⟨-1,part t (fun e => ¬P e),.inr rfl,sub t _,h.crop _,by grind,?_⟩
    intro e he
    obtain ⟨u,v⟩ := mem.mp he
    exact ⟨near _ u, by unfold P at v;grind⟩

def toll (D : Nat) := 2*loss (loss (2*D))

theorem cast1 {j : Nat} (h : 1 ≤ j) : 1 ≤ (j:F) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Semiring.natCast_add,Semiring.natCast_one]
  grind

theorem corridor (D : Nat) (hp : 0 < D) :
    ∃ J N : Nat, 1 ≤ J ∧
    ∀ {s : List V} {t : List E} {x y : V → F} {g a : E → F} {r : E → Quad V},
    Scene s t x y g a r → N < s.length → s.length*s.length ≤ D*t.length →
    ∃ (p R o : F) (u : List E), 0 < R ∧ (o=1 ∨ o= -1) ∧ u ⊆ t ∧ Scene s u x y g a r ∧
      s.length*s.length ≤ toll D*u.length ∧ ∀ e ∈ u, Corridor x (J:F) p R o (r e) := by
  obtain ⟨A,N,ap,h⟩ := polar (F:=F) (V:=V) (E:=E) D hp
  have ha : 0 < A := by omega
  have c : 1 ≤ (A:F) := cast1 ha
  have j : 1 ≤ 8*A*A*A*A :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) ha) ha) ha
  refine ⟨8*A*A*A*A,N,j,?_⟩
  intro s t x y g a r info sz d
  obtain ⟨p,v,vsub,seen,vr,vf⟩ := h info sz d
  obtain ⟨R,w,rp,wsub,m,wr,wf⟩ :=
    seen.radius (p:=p) c vf vr
  obtain ⟨o,z,os,zsub,k,zr,zf⟩ := m.side wf wr
  have id : ((8*A*A*A*A:Nat):F) = 8*(A:F)*(A:F)*(A:F)*(A:F) := by grind
  refine ⟨p,R,o,z,rp,os,fun _ e => vsub (wsub (zsub e)),k,zr,?_⟩
  rw [id]; exact zf

end
end Aperture101.Net

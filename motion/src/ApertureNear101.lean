import ApertureBroom101
/- Every incidence line chooses a closest pair of abscissae, and orders
the remaining two by distance from that pair's first member. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

theorem least {L : Type u} [LE L] [LT L] [Std.IsLinearOrder L] [Std.LawfulOrderLT L]
    (f : V → L) (l : List V) (p : ∃ i, i ∈ l) : ∃ i ∈ l, ∀ j ∈ l, f i ≤ f j := by
  induction l with
  | nil => simp at p
  | cons i l ih =>
    by_cases h : ∃ j, j ∈ l
    · obtain ⟨j,m,a⟩ := ih h
      by_cases q : f i ≤ f j
      · refine ⟨i,by simp,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|v
        · grind
        · have := a _ v; grind
      · refine ⟨j,by simp [m],?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|v
        · grind
        · exact a _ v
    · exact ⟨i,by simp,fun _ m => by rcases List.mem_cons.mp m with rfl|k; grind; exact (h ⟨_, k⟩).elim⟩

structure Quad (V : Type v) where
  P : V
  Q : V
  R : V
  U : V

def Quad.list (q : Quad V) := [q.P,q.Q,q.R,q.U]

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

variable {s : List V} {t : List E} {x y : V → F} {g a : E → F} {q : Quad V} {e : E}

def rad (x : F) := if x ≤ 0 then -x else x
def Quad.size (q : Quad V) (x : V → F) := x q.Q - x q.P

def FourOn (s : List V) (x y : V → F) (g a : E → F) (e : E) :=
  ∃ L : List V, L.Nodup ∧ L.length = 4 ∧
    (∀ i ∈ L, i ∈ s ∧ y i = g e*x i + a e) ∧
    ∀ i ∈ L, ∀ j ∈ L, i ≠ j → x i ≠ x j

structure Chosen (s : List V) (x y : V → F) (g a : E → F) (e : E) (q : Quad V) : Prop where
  nd : q.list.Nodup
  on : ∀ i ∈ q.list, i ∈ s ∧ y i = g e*x i + a e
  pos : 0 < q.size x
  near : rad (x q.R - x q.P) ≤ rad (x q.U - x q.P)
  lower : ∀ i ∈ q.list, ∀ j ∈ q.list, i ≠ j → q.size x ≤ rad (x i-x j)

theorem Chosen.distinct (h : Chosen s x y g a e q)
    {i j : V} (hi : i ∈ q.list) (hj : j ∈ q.list) (ne : i ≠ j) : x i ≠ x j := by
  have := h.lower _ hi _ hj ne
  have := h.pos
  unfold rad at *
  grind

theorem FourOn.closest (h : FourOn s x y g a e) : ∃ q, Chosen s x y g a e q := by
  obtain ⟨L,ln,ll,on,inj⟩ := h
  let lt := fun p : V × V => x p.1 < x p.2
  let P := part (pairs L L) lt
  have occ : ∃ z, z ∈ P := by
    cases L with
    | nil => simp at ll
    | cons i L =>
      cases L with
      | nil => simp at ll
      | cons j L =>
        have m := inj i (by simp) j (by simp) (fun eq => (List.nodup_cons.mp ln).1 (by simp [eq]))
        by_cases v : x i < x j
        · exact ⟨(i,j),mem.mpr ⟨pair_in (by simp) (by simp),v⟩⟩
        · exact ⟨(j,i),mem.mpr ⟨pair_in (by simp) (by simp),show x j < x i by grind⟩⟩
  obtain ⟨⟨p,u⟩,hit,minimal⟩ := least (fun z : V×V => x z.2-x z.1) P occ
  have lo : x p < x u := (mem.mp hit).2
  have pp := (pair_iff.mp (mem.mp hit).1).1
  have pu := (pair_iff.mp (mem.mp hit).1).2
  have nu : p ≠ u := by grind
  have all (i : V) (hi : i ∈ L) (j : V) (hj : j ∈ L) (n : i ≠ j) :
      x u-x p ≤ rad (x i - x j) := by
    have nd := inj i hi j hj n
    by_cases o : x i < x j
    · have min' : x u-x p ≤ x j-x i := minimal (i,j) (mem.mpr ⟨pair_in hi hj,o⟩)
      unfold rad; grind
    · have min' : x u-x p ≤ x i-x j :=
        minimal (j,i) (mem.mpr ⟨pair_in hj hi,show x j < x i by grind⟩)
      unfold rad; grind
  let L' := part L (fun i => i ≠ p)
  let R := part L' (fun i => i ≠ u)
  have nu' : u ∈ L' := mem.mpr ⟨pu,Ne.symm nu⟩
  have rr : R.length = 2 := by
    have k : L'.length+1 = L.length := erase_len ln pp
    have m : R.length+1 = L'.length := erase_len (cell ln) nu'
    omega
  have ndr : R.Nodup := cell (cell ln)
  have data : ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ rad (x i-x p) ≤ rad (x j-x p) := by
    generalize R = z at rr ndr ⊢
    cases z with
    | nil => simp at rr
    | cons i z =>
      cases z with
      | nil => simp at rr
      | cons j z =>
        have ne : i ≠ j := fun eq => (List.nodup_cons.mp ndr).1 (by simp [eq])
        by_cases l : rad (x i-x p) ≤ rad (x j-x p)
        · exact ⟨i,by simp,j,by simp,ne,l⟩
        · exact ⟨j,by simp,i,by simp,Ne.symm ne,by grind⟩
  obtain ⟨i,hi,j,hj,ne,w⟩ := data
  have ai := mem.mp hi
  have aj := mem.mp hj
  have vi := mem.mp ai.1
  have vj := mem.mp aj.1
  let q : Quad V := ⟨p,u,i,j⟩
  have incl : q.list ⊆ L := by
    intro k hk; simp only [Quad.list,q,List.mem_cons,List.not_mem_nil,or_false] at hk; grind
  refine ⟨q,?_,fun _ v => on _ (incl v),show 0 < x u - x p by grind,w,
    fun _ hi _ hj => all _ (incl hi) _ (incl hj)⟩
  simp [q,Quad.list]; grind

variable {r : E → Quad V} {u : List E}

structure Scene (s : List V) (t : List E) (x y : V → F) (g a : E → F) (r : E → Quad V) : Prop where
  sn : s.Nodup
  sp : 0 < s.length
  tn : t.Nodup
  dl : DistinctLines t g a
  marks : ∀ e ∈ t, Chosen s x y g a e (r e)

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem DistinctLines.sub (d : DistinctLines t g a) (st : u ⊆ t) : DistinctLines u g a :=
  fun _ i _ j => d _ (st i) _ (st j)

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Scene.restrict (h : Scene s t x y g a r)
    (st : u ⊆ t) (nu : u.Nodup) : Scene s u x y g a r :=
  ⟨h.sn,h.sp,nu,h.dl.sub st,fun _ e => h.marks _ (st e)⟩

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Scene.crop (h : Scene s t x y g a r) (P : E → Prop) :
    Scene s (part t P) x y g a r :=
  h.restrict (sub t P) (cell h.tn)

theorem Scene.select (h : Scene s t x y g a r) {P : E → V → V → Prop}
    (possible : ∀ e ∈ t, ∃ i ∈ (r e).list, ∃ j ∈ (r e).list, i ≠ j ∧ P e i j) :
    ∃ A B : E → V, Links s t A B ∧ ∀ e ∈ t, P e (A e) (B e) := by
  have pick (e : E) : ∃ k : V × V, e ∈ t →
      k.1 ∈ (r e).list ∧ k.2 ∈ (r e).list ∧ k.1 ≠ k.2 ∧ P e k.1 k.2 := by
    by_cases hit : e ∈ t
    · obtain ⟨i,hi,j,hj,ne,p⟩ := possible e hit
      exact ⟨(i,j),fun _ => ⟨hi,hj,ne,p⟩⟩
    · exact ⟨((r e).P,(r e).Q), fun u => absurd u hit⟩
  let A := fun e => (pick e).choose.1
  let B := fun e => (pick e).choose.2
  have data (e : E) (he : e ∈ t) : A e ∈ s ∧ B e ∈ s ∧ x (A e) ≠ x (B e) ∧
      y (A e) = g e*x (A e)+a e ∧ y (B e) = g e*x (B e)+a e ∧ P e (A e) (B e) := by
    obtain ⟨hi,hj,n,p⟩ := (pick _).choose_spec he
    have m := h.marks _ he
    obtain ⟨ai,ay⟩ := m.on _ hi
    obtain ⟨bi,by'⟩ := m.on _ hj
    exact ⟨ai,bi,m.distinct hi hj n,ay,by',p⟩
  refine ⟨A,B,⟨fun _ he => (data _ he).1,fun _ he => (data _ he).2.1,?_⟩,
    fun _ he => (data _ he).2.2.2.2.2⟩
  intro e he f hf ae be
  obtain ⟨_,_,neq,ci,cj,_⟩ := data _ he
  obtain ⟨_,_,_,di,dj,_⟩ := data _ hf
  exact h.dl.meet he hf neq (ci.symm.trans (by rw [ae];exact di)) (cj.symm.trans (by rw [be];exact dj))

def Between (x : V → F) (p : F) (q : Quad V) := x q.P ≤ p ∧ p ≤ x q.Q

theorem Scene.pin (h : Scene s t x y g a r) {D : Nat} (rate : s.length*s.length ≤ D*t.length) :
    ∃ (p : F) (u : List E), u ⊆ t ∧ Scene s u x y g a r ∧
      s.length*s.length ≤ 2*D*D*u.length ∧ ∀ e ∈ u, Between x p (r e) := by
  obtain ⟨A,B,k,data⟩ := h.select (P:=fun e i j => (r e).P = i ∧ (r e).Q = j)
    (fun e he => ⟨(r e).P,by simp [Quad.list],(r e).Q,by simp [Quad.list],by
       have n := (h.marks _ he).nd
       simp [Quad.list] at n; grind,rfl,rfl⟩)
  have order (e : E) (he : e ∈ t) : x (A e) ≤ x (B e) := by
    have n := (h.marks _ he).pos
    have u := data e he
    unfold Quad.size at n; grind
  obtain ⟨i,_,p⟩ := k.interval h.sn h.tn h.sp rate x x order
  refine ⟨x i,_,sub t _,h.crop _,p,?_⟩
  intro e he
  obtain ⟨ht,w⟩ := mem.mp he
  unfold Between; rw [(data _ ht).1,(data _ ht).2]; exact w

end
end Aperture101.Net

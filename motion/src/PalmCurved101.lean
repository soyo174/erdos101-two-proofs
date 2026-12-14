import PalmLocal101
import PalmChart101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Abel.Palette
variable {δ : K} {P : Abel.Palette.Task K} {V : Type}
  {i j q r : Triple K} 

def On (p : Form K) (δ x y z : K) (i : Triple K) :=
  Tube δ (vars x y z) (vars i.u i.v i.z) ∧ p.at3 i.u i.v i.z = 0

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem On.eqn (h : On p δ x y z i) : p.eqn id i.u i.v i.z = 0 := h.2

theorem On.balance (h : On p δ x y z i) (k : On p δ x y z j) :
    let D := p.step (scalar id) (vars i.u i.v i.z) (vars j.u j.v j.z)
    (j.u-i.u)*D .x + (j.v-i.v)*D .y + (j.z-i.z)*D .z = 0 := by
  have f := p.balance id i.u j.u i.v j.v i.z j.z
  rw [h.eqn,k.eqn] at f
  exact f.symm.trans (by grind)

structure Patch (p : Form K) (δ x y z : K) (P : Abel.Palette.Task K) : Prop where
  sign : Clear p (vars x y z) δ
  on : ∀i, level P i → On p δ x y z i
  ban : ∀r : Net8 K, ¬ r.traces p δ x y z

variable (h : Patch p δ x y z P)
include h

theorem Patch.two (a : level P i) (b : level P j)
    (e : (i.u=j.u ∧ i.v=j.v) ∨ (i.v=j.v ∧ i.z=j.z) ∨ (i.z=j.z ∧ i.u=j.u)) : i=j := by
  have u := h.on i a
  have v := h.on j b
  have q := u.balance v
  have ax := (h.sign .x _ _ u.1 v.1).ne
  have ay := (h.sign .y _ _ u.1 v.1).ne
  have az := (h.sign .z _ _ u.1 v.1).ne
  cases i;cases j;simp only at *;grind

omit h in
theorem same_side {u v s t w : K} (a : Sign u v) (b : Sign s t)
    (i : x*u+w*s=0) (j : y*v+w*t=0) (n : w ≠ 0) : Sign x y := by
  have nu := a.ne
  have ns := b.ne
  have nv : v ≠ 0 := by unfold Sign at a;grind
  have nt : t ≠ 0 := by unfold Sign at b;grind
  have pos (r l : K) (e : Sign r l) : 0<r*l := by
    rcases e with ⟨c,d⟩|⟨c,d⟩
    · exact OrderedRing.mul_pos c d
    have := OrderedRing.mul_pos (show 0< -r by grind) (show 0< -l by grind)
    grind
  have pp := pos u v a
  have ww := pos w w (by unfold Sign;grind)
  have pu := OrderedRing.mul_pos ww (pos s t b)
  have pw : x*y*(u*v)=w*w*(s*t) := by grind
  have px : 0 < x*y := by
    apply Classical.byContradiction
    intro no
    have low := OrderedRing.mul_le_mul_of_nonneg_right (show x*y ≤ 0 by grind) (Std.le_of_lt pp)
    rw [pw,Semiring.zero_mul] at low
    grind
  unfold Sign
  by_cases e : 0 < x
  · have f : 0<y := by
      apply Classical.byContradiction
      intro no
      have := OrderedRing.mul_pos e (show 0 < -y by grind)
      grind
    exact .inl ⟨e,f⟩
  have e' : x<0 := by grind
  have f : y<0 := by
    apply Classical.byContradiction
    intro no
    have := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < y by grind)
    grind
  exact .inr ⟨e',f⟩

theorem Patch.rise (a : chart P (i,j)) (b : chart P (q,r)) (u : i.u=q.u)
    (v : j.u=r.u) (ne : (i,j)≠(q,r)) :
    (i.v<q.v ∧ j.v<r.v) ∨ (q.v<i.v ∧ r.v<j.v) := by
  obtain ⟨oi,oj,e,_⟩ := a
  obtain ⟨oq,or',f,_⟩ := b
  change i.z=j.z at e
  change q.z=r.z at f
  have nz : q.z-i.z≠0 := by
    intro en
    have w := h.two oi oq (.inr (.inr ⟨by grind,u⟩))
    have t := h.two oj or' (.inr (.inr ⟨by grind,v⟩))
    exact ne (Prod.ext w t)
  have m := h.on i oi
  have n := h.on j oj
  have l := h.on q oq
  have k := h.on r or'
  have sy := (h.sign .y _ _ m.1 l.1).trans (h.sign .y _ _ n.1 k.1)
  have sz := (h.sign .z _ _ m.1 l.1).trans (h.sign .z _ _ n.1 k.1)
  have b₁ := m.balance l
  have b₂ := n.balance k
  have t := same_side (x:=q.v-i.v) (y:=r.v-j.v) sy sz (by grind) (by grind) nz
  unfold Sign at t
  grind

theorem Patch.rigid (a : chart P (i,j)) (b : chart P (q,r))
    {i' j' q' r' : Triple K}
    (c : chart P (i',j')) (d : chart P (q',r'))
    (ac : i.u=q.u) (bc : j.u=r.u) (a'c : i'.u=q'.u) (b'c : j'.u=r'.u)
    (nv : i.v ≠ q.v)
    (eq : i.v=i'.v) (fq : j.v=j'.v) (gq : q.v=q'.v) (hq : r.v=r'.v) :
    (i.u,j.u)=(i'.u,j'.u) := by
  obtain ⟨oi,oj,zij,nij⟩ := a
  obtain ⟨oq,or',zqr,_⟩ := b
  obtain ⟨oi',oj',zij',nij'⟩ := c
  obtain ⟨oq',or'',zqr',_⟩ := d
  change i.z=j.z at zij
  change q.z=r.z at zqr
  change i'.z=j'.z at zij'
  change q'.z=r'.z at zqr'
  have ui := h.on i oi
  have uj := h.on j oj
  have uq := h.on q oq
  have ur := h.on r or'
  have ui' := h.on i' oi'
  have uj' := h.on j' oj'
  have uq' := h.on q' oq'
  have ur' := h.on r' or''
  by_cases eu : i.u=i'.u
  · have xi := h.two oi oi' (.inl ⟨eu,eq⟩)
    have xj := h.two oj oj' (.inr (.inl ⟨fq,by grind⟩))
    exact Prod.ext eu (congrArg Triple.u xj)
  have ei : i'.u ≠ j'.u := fun t => nij' (h.two oi' oj' (.inr (.inr ⟨zij',t⟩)))
  apply False.elim
  apply h.ban ⟨i.u,i'.u,i.v,q.v,j.u,j'.u,j.v,r.v,⟨i.z,i'.z,q.z,q'.z⟩⟩
  have o : p.eqn id j.u j.v i.z = 0 := by rw [zij];exact uj.eqn
  have il : p.eqn id i'.u i.v i'.z = 0 := by rw [eq];exact ui'.eqn
  have ir : p.eqn id j'.u j.v i'.z = 0 := by rw [fq,zij'];exact uj'.eqn
  have jl : p.eqn id i.u q.v q.z = 0 := by rw [ac];exact uq.eqn
  have jr : p.eqn id j.u r.v q.z = 0 := by rw [bc,zqr];exact ur.eqn
  have tl : p.eqn id i'.u q.v q'.z = 0 := by rw [a'c,gq];exact uq'.eqn
  have tr : p.eqn id j'.u r.v q'.z = 0 := by rw [b'c,hq,zqr'];exact ur'.eqn
  exact ⟨⟨ui.1 .x,ui'.1 .x,ui.1 .y,uq.1 .y,ui.1 .z,ui'.1 .z,uq.1 .z,uq'.1 .z⟩,
    ⟨uj.1 .x,uj'.1 .x,uj.1 .y,ur.1 .y,ui.1 .z,ui'.1 .z,uq.1 .z,uq'.1 .z⟩,
    ⟨ui.eqn,il,jl,tl⟩,⟨o,ir,jr,tr⟩,eu,nv,ei⟩

theorem Patch.curved : Curved P := by
  refine ⟨fun _ _ a b u v => h.two a b (.inl ⟨u,v⟩),
    fun _ _ a b v z => h.two a b (.inr (.inl ⟨v,z⟩)),
    fun _ _ a b z u => h.two a b (.inr (.inr ⟨z,u⟩)),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨q,r⟩ a b u n
    exact h.rise a b (congrArg Prod.fst u) (congrArg Prod.snd u) n
  rintro ⟨i,j⟩ ⟨q,r⟩ ⟨i',j'⟩ ⟨q',r'⟩ a b c d u v n e f
  exact h.rigid a b c d (congrArg Prod.fst u) (congrArg Prod.snd u)
    (congrArg Prod.fst v) (congrArg Prod.snd v) n
    (congrArg Prod.fst e) (congrArg Prod.snd e) (congrArg Prod.fst f) (congrArg Prod.snd f)

omit h in
theorem Form.bent (cp : Supremum K)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (ht : p.twist x y z ≠ 0) :
    ∃ δ : K, 0<δ ∧ ∀ P : Abel.Palette.Task K,
      (∀u v r d, Focus P u v r d → On p δ x y z ⟨u,v,r⟩) → Curved P := by
  obtain ⟨w,pw,g⟩ := Form.clear cp hx hy hz
  obtain ⟨t,pt,f⟩ := Form.rigid cp hx hy hz ht
  obtain ⟨v,pv,vw,vt⟩ := small pw pt
  refine ⟨v,pv,fun _ ok => Patch.curved ⟨g.small vw,?_,?_⟩⟩
  · rintro i ⟨d,u⟩;exact ok _ _ _ _ u
  rintro r ⟨l,m,i,j,y₁,y₂,y₃⟩
  have inc {a b c d Z} (k : Near v a b c d Z x y z) : Near t a b c d Z x y z := by
    obtain ⟨a,b,c,d,r,s,u,f⟩ := k
    exact ⟨a.widen vt,b.widen vt,c.widen vt,d.widen vt,r.widen vt,s.widen vt,u.widen vt,f.widen vt⟩
  exact f r ⟨inc l,inc m,i,j,y₁,y₂,y₃⟩

open Array101.Hol Array101.Hol.Physical

omit h in
theorem Form.bent_sparse (cp : Supremum K) (bar : Barrier V K) (cg : Cages V K)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (ht : p.twist x y z ≠ 0) :
    ∃ δ : K, 0<δ ∧ ∀ P : Abel.Palette.Task K,
      (∀u v r d, Focus P u v r d → On p δ x y z ⟨u,v,r⟩) → Avoid V P := by
  obtain ⟨δ,pd,f⟩ := Form.bent cp hx hy hz ht
  exact ⟨δ,pd,fun P g => (f P g).avoid bar cg cp⟩

end
end Array101.Bend
#print axioms Array101.Bend.Form.bent_sparse

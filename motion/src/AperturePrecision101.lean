import ApertureDebts101
/- Inverse precision is a natural, chosen *after* all constants governing density. -/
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

variable {ε : K}

theorem precision (cp : Supremum K) (R : K) (p : 0<ε) :
    ∃N:Nat,0<N ∧ 8*R≤(N:K)*ε := by
  apply Classical.byContradiction
  intro miss
  let Q := fun z:K=>∃N:Nat,0<N ∧ z=(N:K)*ε
  have bd : ∀z,Q z→z≤8*R := by
    rintro z ⟨N,h,rfl⟩
    have no : ¬ 8*R≤(N:K)*ε := fun r=>miss ⟨_,h,r⟩
    grind
  obtain ⟨z,g,q⟩ := cp Q ⟨(↑(1:Nat):K)*ε,1,by decide,rfl⟩ ⟨_,bd⟩
  have low : z≤z-ε := by
    refine q _ ?_
    rintro _ ⟨N,h,rfl⟩
    have t : (↑(N+1):K)*ε≤z := g _ ⟨N+1,by omega,rfl⟩
    rw [Semiring.natCast_add] at t;grind
  grind

theorem lower (p : 0<N) (h : (N:K)*rad (r-u)<1) : Box 1 ((N:K)*(r-u)) := by
  have q : 1≤(N:K) := cast1 p
  have bd := (rad_box _ _).mp (Std.le_refl (rad (r-u)))
  have a := OrderedRing.mul_le_mul_of_nonneg_left bd.1 (show 0≤(N:K) by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_left bd.2 (show 0≤(N:K) by grind)
  unfold Box;grind

theorem ratio_spread {p q v w d : K} (dp : 0<d) (pay : 8*R≤d*ε)
    (vp : 1≤v) (wp : 1≤w) (p0 : Box (2*R) p) (v0 : Box (2*R) v)
    (dx : Box 2 (d*(p-q))) (dy : Box 2 (d*(v-w))) :
    Box ε (p/v-q/w) := by
  have vv := OrderedRing.mul_pos (show 0<v by grind) (show 0<w by grind)
  have den := le_mul vp wp (show (0:K)≤1 by grind) (by grind)
  have test := OrderedRing.mul_pos dp vv
  have m : p/v*v=p := by
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc]
    have eq : v⁻¹*v=1 := by grind
    rw [eq,Semiring.mul_one]
  have k : q/w*w=q := by
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc]
    have eq : w⁻¹*w=1 := by grind
    rw [eq,Semiring.mul_one]
  have id : (p/v-q/w)*(d*(v*w))=v*(d*(p-q))-p*(d*(v-w)) := by
    have a := congrArg (fun t=>d*w*t) m
    have b := congrArg (fun t=>d*v*t) k
    grind
  have a := v0.prod dx
  have b := p0.prod dy
  unfold Box at *
  have r0 : 0≤d*ε := by grind
  have c := OrderedRing.mul_le_mul_of_nonneg_left den r0
  exact ⟨cancel test (by grind),cancel test (by grind)⟩


theorem Trusted.spread
    (w : Trusted s t P x y Z H N L (debts s t aa bb cc))
    (hn : 0<N) (g : FrameGraph s t (point x y))
    (sep : Gap dots t x) (box : ∀i∈s, Box R (x i)) (pay : 8*R≤(N:K)*ε)
    (ep : e∈P) (ft : f∈t) (near : Radar.dist s x y Z e f≤L)
    (a : aa e.a=aa f.a) (b : bb e.b=bb f.b) (c : cc e.c=cc f.c) :
    Box ε (Aperture101.ratio dots x e-Aperture101.ratio dots x f) := by
  have et := w.1.subset ep
  have bill (i j : V) (ei : attends e i) (fj : attends f j)
      (cost : i≠j → (i,j)∈debts s t aa bb cc) :
      Box 1 ((N:K)*(x j-x i)) := by
    by_cases eq : i=j
    · subst j;unfold Box;grind
    exact lower hn (w.2.2 _ ep _ ft near i j (cost eq) ei fj)
  have ve := g.g.vertices _ et
  have vf := g.g.vertices _ ft
  have da := bill e.a f.a (.inl rfl) (.inl rfl) (fun ne=>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (owing (role:=Quad.a) ve.1 vf.1 et ft rfl rfl a ne)))))
  have db := bill e.b f.b (.inr (.inl rfl)) (.inr (.inl rfl)) (fun ne=>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (owing (role:=Quad.b) ve.2.1 vf.2.1 et ft rfl rfl b ne)))))
  have dc := bill e.c f.c (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl))) (fun ne=>
    List.mem_append.mpr (.inr
      (owing (role:=Quad.c) ve.2.2.1 vf.2.2.1 et ft rfl rfl c ne)))
  have a0 := box _ ve.1
  have b0 := box _ ve.2.1
  have c0 := box _ ve.2.2.1
  have ge : x e.a+1≤x e.b := (sep _ et _ et).1
  have gf : x f.a+1≤x f.b := (sep _ ft _ ft).1
  have pos : (1:K)≤N := cast1 hn
  change Box ε ((x e.c-x e.a)/(x e.b-x e.a)-(x f.c-x f.a)/(x f.b-x f.a))
  unfold Box at da db dc a0 b0 c0
  apply ratio_spread (by grind) pay (by grind) (by grind) <;> unfold Box <;> grind

theorem Trusted.same
    (w : Trusted s t P x y Z H N L (debts s t aa bb cc))
    (hn : 0<N) (g : FrameGraph s t (point x y))
    (sep : Gap dots t x) (box : ∀i∈s, Box R (x i)) (pay : 8*R≤(N:K)*ε)
    (sub : Q⊆P) (near : ∀e∈Q,∀f∈Q,Radar.dist s x y Z e f≤L) :
    ∀e∈Q,∀f∈Q,aa e.a=aa f.a→bb e.b=bb f.b→cc e.c=cc f.c→
      Box ε (Aperture101.ratio dots x e-Aperture101.ratio dots x f) :=
  fun _ ep _ fp => w.spread hn g sep box pay (sub ep) (w.1.subset (sub fp)) (near _ ep _ fp)

end
end Aperture101.Burst

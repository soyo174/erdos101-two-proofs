import AbelFamily101
import AbelBall101
/-! A geometry-neutral API for the two points where the supplied ZIP
uses the no-five hypothesis: propagation of one cubic through a 40-grid
and the bound on the marks with two labels on any such cubic. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

open Array101.Law
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {g f : E → K} {W : List (G × G)} {D : Nat} {l : List E}
  {Curve : (V → Prop) → Prop}

structure Tile (t : List E) (r : Row V E) (m : Nat) (X Y Z : Nat → V) : Prop where
  xi : ∀ i < m, ∀ j < m, X i = X j → i = j
  yi : ∀ i < m, ∀ j < m, Y i = Y j → i = j
  zi : ∀ i, 1 ≤ i → i ≤ m → ∀ j, 1 ≤ j → j ≤ m → Z i = Z j → i = j
  cells : ∀ i j : Nat, i < m → j < m → 1 ≤ i+j → i+j ≤ m →
    ∃ e ∈ t, r.A e = X i ∧ r.B e = Y j ∧ r.C e = Z (i+j)

def fullAxis (R : V → Prop) (m : Nat) (X : Nat → V) := ∀ i < m, R (X i)

def Travel (t : List E) (r : Row V E) (m : Nat) (R : V → Prop) :=
  ∀ X Y Z, Tile t r m X Y Z → (fullAxis R m X ∨ fullAxis R m Y) →
    fullAxis R m X ∧ fullAxis R m Y

def Produce (t : List E) (r : Row V E) (m : Nat) (Curve : (V → Prop) → Prop) :=
  ∀ X Y Z, Tile t r m X Y Z → ∃ R, Curve R ∧ fullAxis R m X ∧
    fullAxis R m Y ∧ Travel t r m R

def pair (t : List E) (r : Row V E) (R : V → Prop) :=
  count t fun e => R (r.A e) ∧ R (r.B e)

structure Rectangles (t : List E) (r : Row V E) (m : Nat) (W : List I)
    (node : I → Nat → Nat → E) : Prop where
  cell : ∀ z ∈ W, node z 0 0 ∈ t
  tile : ∀ z ∈ W, Tile t r m (fun i => r.A (node z i 0))
    (fun i => r.B (node z 0 i)) (fun i => r.C (node z (i-1) 1))
  sameA : ∀ z ∈ W, ∀ v ∈ W, r.A (node z 0 0) = r.A (node v 0 0) →
    ∀ i < m, r.A (node z i 0) = r.A (node v i 0)
  sameB : ∀ z ∈ W, ∀ v ∈ W, r.B (node z 0 0) = r.B (node v 0 0) →
    ∀ i < m, r.B (node z 0 i) = r.B (node v 0 i)
  unique : ∀ z ∈ W, ∀ v ∈ W, r.A (node z 0 0) = r.A (node v 0 0) →
    r.B (node z 0 0) = r.B (node v 0 0) → z = v

theorem Rectangles.bill {W : List I} {node : I → Nat → Nat → E}
    (w : Rectangles t r m W node)
    (n : 0 < s.length) (gr : Ground r s t) (pm : 0 < m)
    (clean : W.Nodup) (dense : s.length*s.length ≤ D*W.length)
    (draw : Produce t r m Curve) :
    ∃ R, Curve R ∧ s.length*s.length ≤ shade D * pair t r R := by
  let A := fun z => r.A (node z 0 0)
  let B := fun z => r.B (node z 0 0)
  have inside : ∀ z ∈ W, A z ∈ s ∧ B z ∈ s :=
    fun _ h => ⟨(gr _ (w.cell _ h)).1,(gr _ (w.cell _ h)).2.1⟩
  obtain ⟨i,hi,large⟩ := ball clean n inside w.unique dense
  obtain ⟨R,ok,ax,_,move⟩ := draw _ _ _ (w.tile i hi)
  refine ⟨R,ok,Nat.le_trans large (Nat.mul_le_mul_left _ ?_)⟩
  apply charge (f:=fun z => node z 0 0) (List.filter_sublist.nodup clean)
  · intro z hz
    obtain ⟨inW,j,hj,a,b⟩ := select_in hz
    have left := (move _ _ _ (w.tile j hj) (.inl (fun u hu => by
      change R (r.A (node j u 0)); rw [w.sameA j hj i hi a u hu]; exact ax _ hu))).2
    have right := move _ _ _ (w.tile z inW) (.inr (fun u hu => by
      change R (r.B (node z 0 u)); rw [← w.sameB j hj z inW b u hu]; exact left _ hu))
    exact selected.mpr ⟨w.cell z inW,right.1 _ pm,right.2 _ pm⟩
  · intro z hz v hv eq
    exact w.unique _ (select_in hz).1 _ (select_in hv).1 (congrArg r.A eq) (congrArg r.B eq)

theorem Family.rectangles (P : Family s t r a b c h W l m D)
    (room : 1 < m) (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f)
    (np : 0 < s.length) :
    ∃ node, Rectangles t r m W node := by
  have pop := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos np np) P.count)
  obtain ⟨z0,h0⟩ := List.exists_mem_of_length_pos pop
  let node := fun z i j => if e : z ∈ W then (P.grid z e).node i j else (P.grid z0 h0).node i j
  have eq : ∀ z, ∀ e : z ∈ W, node z = (P.grid z e).node :=
    fun z e => by funext i j; simp [node,e]
  have mem : ∀ z ∈ W, ∀ i < m, ∀ j < m, node z i j ∈ l := by
    intro z e i hi j hj; rw [eq z e]; exact (P.grid z e).valid _ _ hi hj
  have codeX : ∀ z ∈ W, ∀ i < m, ∀ j < m, a (r.A (node z i j)) = z.1 + i • h := by
    intro z e i hi j hj; rw [eq z e]; exact (P.grid z e).row _ _ hi hj
  have codeY : ∀ z ∈ W, ∀ i < m, ∀ j < m, b (r.B (node z i j)) = z.2 + j • h := by
    intro z e i hi j hj; rw [eq z e]; exact (P.grid z e).col _ _ hi hj
  have x0 : ∀ z ∈ W, a (r.A (node z 0 0)) = z.1 := by
    intro z e; rw [codeX z e _ (by omega) _ (by omega),zero_nsmul,add_zero]
  have y0 : ∀ z ∈ W, b (r.B (node z 0 0)) = z.2 := by
    intro z e; rw [codeY z e _ (by omega) _ (by omega),zero_nsmul,add_zero]
  refine ⟨node,fun z e => P.sub.subset (mem z e _ (by omega) _ (by omega)),?_,?_,?_,?_⟩
  · intro z e
    rw [eq z e]
    let J := P.grid z e
    have gp : Gap r l x := fun _ u _ v => gap _ (P.sub.subset u) _ (P.sub.subset v)
    have sz : Sharp l g f := fun _ u _ v => sharp _ (P.sub.subset u) _ (P.sub.subset v)
    have lt : Light l r x y g f := fun _ u => lit _ (P.sub.subset u)
    obtain ⟨ix,iy,iz⟩ := J.axes P.code P.nonzero gp lt sz room
    refine ⟨ix,iy,iz,?_⟩
    intro i j hi hj lo up
    have here := J.valid _ _ hi hj
    refine ⟨J.node i j,P.sub.subset here,?_,?_,?_⟩
    · apply (P.code.row _ here _ (J.valid i 0 hi (by omega))).mpr
      rw [J.row _ _ hi hj,J.row _ _ hi (by omega)]
    · apply (P.code.col _ here _ (J.valid 0 j (by omega) hj)).mpr
      rw [J.col _ _ hi hj,J.col _ _ (by omega) hj]
    · apply (P.code.dia _ here _ (J.valid (i+j-1) 1 (by omega) room)).mpr
      rw [J.diagonal P.code _ _ hi hj,J.diagonal P.code _ _ (by omega) room,
        Nat.sub_add_cancel lo]
  · intro z e v u tax i hi
    apply (P.code.row _ (mem _ e _ hi 0 (by omega)) _ (mem _ u _ hi 0 (by omega))).mpr
    simp only [Function.comp_apply]
    rw [codeX _ e _ hi _ (by omega),codeX _ u _ hi _ (by omega),←x0 _ e,←x0 _ u,tax]
  · intro z e v u tax i hi
    apply (P.code.col _ (mem _ e 0 (by omega) _ hi) _ (mem _ u 0 (by omega) _ hi)).mpr
    simp only [Function.comp_apply]
    rw [codeY _ e _ (by omega) _ hi,codeY _ u _ (by omega) _ hi,←y0 _ e,←y0 _ u,tax]
  · intro z e v u ax bx
    exact Prod.ext ((x0 _ e).symm.trans ((congrArg a ax).trans (x0 _ u)))
      ((y0 _ e).symm.trans ((congrArg b bx).trans (y0 _ u)))

theorem Weak.curve (H : Weak t r a b c)
    (hj : HJ m (rate d m)) (room : 0 < m)
    (pd : 0 < d) (sn : s.Nodup) (nd : t.Nodup)
    (big : start d m hj < s.length) (dense : s.length*s.length ≤ d*t.length)
    (gr : Ground r s t)
    (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f)
    (draw : Produce t r (m+1) Curve) :
    ∃ R, Curve R ∧ s.length*s.length ≤ shade (fee d m hj) * pair t r R := by
  obtain ⟨_,_,_,⟨F⟩⟩ := H.blocks hj pd sn nd big dense gr
  have pos : 0 < s.length := by omega
  obtain ⟨_,grid⟩ := F.rectangles (by omega) gap lit sharp pos
  exact grid.bill pos gr (by omega) F.clean F.count draw

end
end Array101.Abel

#print axioms Array101.Abel.Weak.curve
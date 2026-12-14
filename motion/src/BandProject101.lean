import BandFusion101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open CapAD101 (Quad)
open Aperture101 Aperture101.Meridian
open Array101.Hol.Physical (Barrier sides)
open CapVal101 CapViewAD101
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K]
  {s : List V} {t : List (Quad V)} {a b c j : Quad V → V} {u v x y : V → K}
  {F : V → Map K} {w : Quad V → K×K} {R : K} {n d k A : Nat}

def isolate (t : List (Quad V)) (x : V → K) (a b : Quad V → V) :=
  ∀e∈t, x (a e)≠x (b e)

def anchoredAt (t : List (Quad V)) (x : V → K) (a : Quad V → V) (X : K) :=
  ∀e∈t,x (a e)=X

def traced (t : List (Quad V)) (x y : V → K) (w : Quad V → K×K) (a : Quad V → V) :=
  ∀e∈t, Aperture101.On x y (w e) (a e)

def lines (X Y : K) (x y : V → K) (i : V) : Map K :=
  if h : X≠x i ∧ Y≠x i then
    let m := (Y-x i)*(X-x i)⁻¹
    ⟨m,y i-m*y i,by
      have : X-x i≠0 := by grind
      have : Y-x i≠0 := by grind
      unfold m;grind⟩
  else 1

theorem line_product {X Y : K} {i : V} (h : X≠x i) (g : Y≠x i) :
    (lines X Y x y i).m * (X-x i) = Y-x i := by
  have inv := Field.inv_mul_cancel (show X-x i≠0 by grind)
  rw [lines,dif_pos ⟨h,g⟩]
  dsimp
  grind

theorem line_on {X Y : K} {i : V} (h : X≠x i) (g : Y≠x i)
    (m n : K) (b : y i=m*x i+n) :
    (lines X Y x y i).atX (m*X+n) = m*Y+n := by
  have r := congrArg (m*·) (line_product (y:=y) h g)
  have w : (lines X Y x y i).c=y i-(lines X Y x y i).m*y i := by
    rw [lines,dif_pos ⟨h,g⟩]
  unfold Map.atX
  rw [w];grind

theorem apart {X Y : K} (off : X≠Y) {i j : V}
    (hi : X≠x i) (gi : Y≠x i) (hj : X≠x j) (gj : Y≠x j) (ne : x i≠x j) :
    lines X Y x y i ≠ lines X Y x y j := by
  intro eq
  have a := line_product (y:=y) hi gi
  have b := line_product (y:=y) hj gj
  rw [eq] at a
  have p : ((lines X Y x y j).m-1)*(x i-x j)=0 := by grind
  have : (lines X Y x y j).m=1 := by grind
  rw [this] at b;grind

theorem route {X Y : K} (la : anchoredAt t x a X) (lb : anchoredAt t x b Y)
    (ta : traced t x y w a) (tb : traced t x y w b) (tc : traced t x y w c)
    (ac : isolate t x a c) (bc : isolate t x b c) :
    Rides t a b c y y (lines X Y x y) := by
  intro e he
  have l := ta _ he
  have r := tb _ he
  unfold Aperture101.On at l r
  rw [l,r,la _ he,lb _ he]
  exact line_on (by rw [←la _ he]; exact ac _ he) (by rw [←lb _ he]; exact bc _ he)
    _ _ (tc _ he)

theorem crossing {J : V → Map K} (cf : Rides t a b c u v F)
    (jf : Rides t a b j u v J) (ne : ∀e∈t,F (c e)≠J (j e)) :
    Guard t a b c j u v F := by
  intro e he f hf eq yes
  have cf₁ := cf _ he
  have cf₂ := cf _ hf
  have jf₁ := jf _ he
  have jf₂ := jf _ hf
  rw [←eq] at jf₂
  rcases yes with z|z
  · exact Map.injective (jf₁.trans (z.trans jf₂.symm))
  rw [←z] at cf₂
  exact Classical.byContradiction fun n => ne _ he
    (Map.pair (cf₁.trans jf₁.symm) (cf₂.trans jf₂.symm) n)

theorem reveal {e f : Quad V} (la : ∀e∈t, ∀f∈t, x (a e)=x (a f))
    (lb : ∀e∈t, ∀f∈t, x (b e)=x (b f)) (diff : isolate t x a b)
    (ta : traced t x y w a) (tb : traced t x y w b)
    (he : e∈t) (hf : f∈t)
    (ya : y (a e)=y (a f)) (yb : y (b e)=y (b f)) : w e=w f := by
  have p := diff e he
  have f1 := ta _ hf
  have f2 := tb _ hf
  have e1 := ta _ he
  have e2 := tb _ he
  unfold Aperture101.On at *
  rw [←la _ he _ hf,←ya] at f1
  rw [←lb _ he _ hf,←yb] at f2
  have : ((w e).1-(w f).1)*(x (a e)-x (b e))=0 := by grind
  have p : (w e).1=(w f).1 := by grind
  exact Prod.ext p (by rw [p] at e1;grind)
end
end Array101.Band
#print axioms Array101.Band.reveal
#print axioms Array101.Band.apart
#print axioms Array101.Band.crossing
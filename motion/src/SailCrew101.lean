import SailFigure101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

structure Coeff (u v w R S:K):Prop where
  left : R ≠ 0
  right : S ≠ 0
  unit : R+S=1
  tilt : u*R+v*S=w

theorem coeff (u v w:K) (p:u≠v) (q:u≠w) (r:v≠w) : ∃R S,Coeff u v w R S := by
  have d := Field.mul_inv_cancel (show v-u ≠ 0 by grind)
  let R := (v-w)*(v-u)⁻¹
  let S := 1-R
  have h : u*R+v*S=w := by unfold S R; grind
  exact ⟨R,S,by constructor <;> unfold S at * <;> grind⟩

variable {R S T U X₁ X₂ X₃:K}
theorem Coeff.heights (g:Plot t a b c j x y w) (z:Coeff X₁ X₂ X₃ R S)
    (i:e∈t) (ha:x (a e)=X₁) (hb:x (b e)=X₂) (hc:x (c e)=X₃) :
    y (c e)=R*y (a e)+S*y (b e) := by
  have A := g.one _ i
  have B := g.two _ i
  have C := g.three _ i
  unfold Rail.passes Rail.ht sky at A B C
  have := z.tilt
  have := z.unit
  grind

structure Crew (q:List (Figure K)) (A B C G H:List K) (R S T U:K) (N:Nat) : Prop where
  clean : q.Nodup
  one : ∀e∈q,e.A∈A
  two : ∀e∈q,e.B∈B
  three : ∀e∈q,e.C∈C
  goal : ∀e∈q,e.G∈G
  aux : ∀e∈q,e.H∈H
  ca : A.length≤N
  cb : B.length≤N
  cc : C.length≤N
  ch : H.length≤N
  nr : R≠0
  ns : S≠0
  nt : T≠0
  nu : U≠0
  start : ∀e∈q,e.C=R*e.A+S*e.B
  finish : ∀e∈q,e.C=T*e.G+U*e.H

theorem Tower.assemble (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w)
    (he:e∈t) (p:E×E) (hp:p∈fleet t a b c x y X e)
    (one:Coeff (x (a e)) (x (b e)) (x (c e)) R S)
    (two:Coeff X (x (b p.2)) (x (c e)) T U) :
    Crew (figures t a b c x y X e)
      (shelf t a x y (x (a e))) (shelf t b x y (x (b e))) (shelf t c x y (x (c e)))
      (shelf t a x y X) (shelf t b x y (x (b p.2))) R S T U (d*m/h) := by
  have cp := cargo z.colour he hp
  refine ⟨OrderCut.nodup _ _,?_,?_,?_,?_,?_,shelf_bound z.θ.one z.heights.one z.hp _,
    shelf_bound z.θ.two z.heights.two z.hp _,shelf_bound z.θ.three z.heights.three z.hp _,
    shelf_bound z.θ.two z.heights.two z.hp _,one.left,one.right,two.left,two.right,?_,?_⟩
  all_goals
    intro f hf
    obtain ⟨m,hm,rfl⟩:=bank_in.mp hf
    have i := cargo z.colour he hm
  · exact shelved i.left i.ax
  · exact shelved i.left i.bx
  · exact shelved i.left i.cx
  · exact shelved i.right i.gx
  · exact shelved i.right (i.same cp z.colour)
  · exact one.heights g i.left i.ax i.bx i.cx
  exact (congrArg Prod.snd i.meet).trans (two.heights g i.right i.gx
    (i.same cp z.colour) ((congrArg Prod.fst i.meet).symm.trans i.cx))

end
end Array101.Sail
#print axioms Array101.Sail.Tower.assemble
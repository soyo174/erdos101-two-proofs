import SpurKey101
import TiltUnit101
namespace Array101.Spur
open Classical Lean.Grind Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntSplit selected)
noncomputable section
set_option maxHeartbeats 1100000
variable {V E K I:Type} [Field K] {s:List V} {t l:List E} {a b c:E→V}
  {x y:V→K} {R:K} {n d k M N:Nat} {r:List I} {u v w:I→K}
  {f g:E→I→K} {F G:V→I→K}
open Aperture101.Motion Aperture101.Meridian
open CapAD101 (Quad)
open Array101.Sail (pick)
variable {u₀ v₀ x₀ y₀:K} {A B:Jet K}

variable {J:V→Jet K} {i j l':Role} {T U:List (Quad V)} {Z:Quad V→K×K}

def row (k:Nat) (g h:V→K) (J:V→Jet K) (i:Role) (e:Quad V) :=
  mon (g (pick k i e)) (h (pick k i e)) (J (pick k i e))

def matchAt (g h:V→K) (J:V→Jet K) (u v:V) :=
  pair (g u) (h u) (J u) (g v) (h v) (J v)=0

def bound (d:Nat):=cost 48 (cost 48 (cost 48 d))

theorem carve (g:CapVal101.FrameGraph s T (CapViewAD101.point x y))
    (h:Aperture101.Net.Shines T x y Z)
    (onMark:∀e∈T,Flex k e x (Z e).1 J)
    (size:s.length^2≤d*T.length) (np:0<s.length)
    (i j l':Role) (ii:i≠.D) (jj:j≠.D) (ij:i≠j) (il:i≠l') (jl:j≠l'):
    ∃L:List (Quad V),L.Sublist T ∧ s.length^2≤cost 48 d*L.length ∧
      Rectangle L (pick k i) (pick k j) (matchAt x y J):=by
  have r:Sail.Ready s T (pick k i) (pick k j) (pick k l'):=
    ⟨g.nd,Sail.designate g _,Sail.designate g _,Sail.designate g _,
      fun _ u _ v=>role_unique g (spin_ne k ij) u v,
      fun _ u _ v=>role_unique g (spin_ne k il) u v,
      fun _ u _ v=>role_unique g (spin_ne k jl) u v⟩
  exact panel r size np keys (fun p i=> -dual (x p) (y p) (J p) i)
    (fun p=>mon (x p) (y p) (J p)) (R:=matchAt x y J) (by
      intro p q;unfold matchAt;rw [pair_right]) (fun _ m=>Motion_pair
      (fun _=>Tilt.height h m _) (onMark _ m) ii jj)

theorem spare (g:CapVal101.FrameGraph s T (CapViewAD101.point x y))
    (h:Aperture101.Net.Shines T x y Z)
    (onMark:∀e∈T,Flex k e x (Z e).1 J)
    (sub:U.Sublist T) :
    CapVal101.FrameGraph s U (CapViewAD101.point x y) ∧ Aperture101.Net.Shines U x y Z ∧
      ∀e∈U,Flex k e x (Z e).1 J:=by
  exact ⟨g.restrict (.refl _) sub (fun _ m=>g.g.vertices _ (sub.subset m)),
    fun _ m=>h _ (sub.subset m),fun _ m=>onMark _ (sub.subset m)⟩

structure Mesh (k:Nat) (T:List (Quad V)) (x y:V→K) (J:V→Jet K)
    (F:Role→List (Quad V)) : Prop where
  sub: ∀i,(F i).Sublist T
  paid: ∀i,(F i).length≤48
  holds: ∀i,Holds keys (row k x y J i) (F i) T
  across: ∀i j:Role, i≠.D→j≠.D→i≠j→Rectangle T (pick k i) (pick k j) (matchAt x y J)

theorem opposed_cut (l:Rectangle T (pick k i) (pick k j) (matchAt x y J)):
    Rectangle T (pick k j) (pick k i) (matchAt x y J):=by
  intro e m f n
  have v:=l f n e m
  unfold matchAt at *
  rw [swap,v];grind

theorem weave (g:CapVal101.FrameGraph s T (CapViewAD101.point x y))
    (h:Aperture101.Net.Shines T x y Z)
    (onMark:∀e∈T,Flex k e x (Z e).1 J)
    (size:s.length^2≤d*T.length) (np:0<s.length):
    ∃L:List (Quad V),L.Sublist T ∧ s.length^2≤bound d*L.length ∧
      ∃F:Role→List (Quad V),Mesh k L x y J F:=by
  obtain ⟨A,t₁,d₁,a⟩:=carve g h onMark size np .A .B .C
    (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨g₁,h₁,q₁⟩:=spare g h onMark t₁
  obtain ⟨B,t₂,d₂,b⟩:=carve g₁ h₁ q₁ d₁ np .A .C .B
    (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨g₂,h₂,q₂⟩:=spare g₁ h₁ q₁ t₂
  obtain ⟨L,t₃,d₃,c⟩:=carve g₂ h₂ q₂ d₂ np .B .C .A
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have fa:=a.cut (t₃.trans t₂)
  have fb:=b.cut t₃
  have bases (i:Role):=basis keys (row k x y J i) L
  let F (i:Role):=Classical.choose (bases i)
  have u (i:Role):=Classical.choose_spec (bases i)
  refine ⟨L,t₃.trans (t₂.trans t₁),d₃,F,fun i=>(u i).1,fun i=>(u i).2.1,fun i=>(u i).2.2,?_⟩
  intro i j ii jj ij
  cases i <;> cases j
  · exact False.elim (ij rfl)
  · exact fa
  · exact fb
  · exact False.elim (jj rfl)
  · exact opposed_cut fa
  · exact False.elim (ij rfl)
  · exact c
  · exact False.elim (jj rfl)
  · exact opposed_cut fb
  · exact opposed_cut c
  · exact False.elim (ij rfl)
  · exact False.elim (jj rfl)
  · exact False.elim (ii rfl)
  · exact False.elim (ii rfl)
  · exact False.elim (ii rfl)
  · exact False.elim (ii rfl)

theorem cost_ge (r d:Nat):d≤cost r d:=by
  cases r with
  | zero=>exact Nat.le_refl d
  | succ q=>rw [cost];omega

theorem bound_ge (d:Nat):d≤bound d:=
  Nat.le_trans (cost_ge ..) (Nat.le_trans (cost_ge ..) (cost_ge ..))

theorem Mesh.project {F:Role→List (Quad V)} (m:Mesh k T x y J F) (i:Role)
    (U:Key→K) (b:∀e∈F i,dot keys U (row k x y J i e)=0):
    ∀e∈T,dot keys U (row k x y J i e)=0:=m.holds i U b

theorem Mesh.left {F:Role→List (Quad V)} (m:Mesh k T x y J F) (i:Role)
    (z w:K) (B:Jet K) (b:∀e∈F i,
      pair (x (pick k i e)) (y (pick k i e)) (J (pick k i e)) z w B=0):
    ∀e∈T,pair (x (pick k i e)) (y (pick k i e)) (J (pick k i e)) z w B=0:=by
  intro e h
  rw [pair_left]
  exact m.project i (dual z w B) (fun _ u=>by have q:=b _ u;rw [pair_left] at q;exact q) _ h

theorem Mesh.right {F:Role→List (Quad V)} (m:Mesh k T x y J F) (i:Role)
    (z w:K) (B:Jet K) (b:∀e∈F i,
      pair z w B (x (pick k i e)) (y (pick k i e)) (J (pick k i e))=0):
    ∀e∈T,pair z w B (x (pick k i e)) (y (pick k i e)) (J (pick k i e))=0:=by
  intro e h
  rw [pair_right]
  exact m.project i (fun j=> -dual z w B j)
    (fun _ u=>by have q:=b _ u;rw [pair_right] at q;exact q) _ h

end
end Array101.Spur
#print axioms Array101.Spur.weave

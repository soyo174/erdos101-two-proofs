import ApertureGraft101
import SpurTrio101
/- Uniform pruning precedes arbitrary polynomial tests and general finite blacklists. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

variable {I₁ I₂:Type}
structure Board (V K:Type) where
  s:List V
  t:List (Quad V)
  x:V→K
  y:V→K
  w:Quad V→K×K
  j:V→Jet K
  piv:Role→List (Quad V)

structure Ready (b:Board V K) (k:Nat) (R:K) (D:Nat):Prop where
  raw:Raw b.s b.t b.x b.y b.w R
  cost:b.s.length^2≤D*b.t.length
  flex:∀e∈b.t,Flex k e b.x (b.w e).1 b.j
  net:Mesh k b.t b.x b.y b.j b.piv

omit [Field K] in
theorem debit {t v:List I₁} (h:v.Sublist t) (f:I₁→Prop) :
    count v f≤count t f:=(h.filter _).length_le

omit [Field K] in
theorem count_zero {t:List I₁} {p:I₁→Prop} (f:∀i∈t,¬p i):count t p=0:=by
  have h:Array101.Hol.select t p=[]:=List.eq_nil_iff_forall_not_mem.mpr
    (fun i m=>let a:=Array101.Abel.selected.mp m; f _ a.1 a.2)
  exact congrArg List.length h

omit [Field K] in
theorem add_fee {t:List I₁} {p f g:I₁→Prop} (h:∀i∈t,p i→f i∨g i) :
    count t p≤count t f+count t g:=Radar.count_union t h

omit [Field K] in
theorem cover_fee {t:List I₁} {a:I₂→I₁→Prop} (r:List I₂)
    (f:∀l∈r,q*count t (a l)≤t.length) :
    q*count t (fun i=>∃l∈r,a l i)≤r.length*t.length:=by
  induction r with
  | nil=>rw [count_zero (by simp),Nat.mul_zero];exact Nat.zero_le _
  | cons l r ih=>
    have b:=Nat.mul_le_mul_left q (add_fee (t:=t)
      (p:=fun i=>∃j∈l::r,a j i) (f:=a l) (g:=fun i=>∃j∈r,a j i)
      (by
        rintro _ _ ⟨i,m,u⟩
        rcases List.mem_cons.mp m with rfl|v
        · exact .inl u
        exact .inr ⟨_,v,u⟩))
    rw [Nat.mul_add] at b
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans b (Nat.add_le_add (f _ (List.mem_cons_self ..))
      (ih (fun _ h=>f _ (List.mem_cons_of_mem _ h))))

omit [Field K] in
theorem evade_fee {t:List I₁} {a:I₂→I₁→Prop} (r:List I₂)
    (p:0<t.length) (c:r.length<q) (f:∀l∈r,q*count t (a l)≤t.length):
    ∃e∈t,∀l∈r,¬a l e:=by
  apply Classical.byContradiction
  intro no
  have h(e)(m:e∈t):∃l∈r,a l e:=by
    apply Classical.byContradiction
    intro b;exact no ⟨e,m,fun j h v=>b ⟨j,h,v⟩⟩
  have b:=cover_fee r f
  unfold count at b
  rw [List.filter_eq_self.mpr (fun e u=>@_root_.decide_eq_true _
      (Classical.propDecidable _) (h e u))] at b
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right c p) b

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem carve (g:Refined V R k J) (n N q:Nat):
    ∃b:Board V K,Ready b k R (bound J) ∧ N<b.s.length ∧
      ∀d≤n,clearRow d 5 q b.t (row5 k b.x b.w) :=by
  obtain ⟨s,t,x,y,w,r,p,o,⟨U,f⟩,h⟩:=g n (bound J*q) (N^2)
  have z:=(sides r.gr).2.2
  have a:N<s.length:=Nat.lt_of_not_ge (fun e=>Nat.not_le_of_lt p
    (Nat.le_trans z (Nat.pow_le_pow_left e _)))
  obtain ⟨L,l,u,F,i⟩:=weave r.gr r.sh f o (by omega)
  have raw:Raw s L x y w R:=
    ⟨r.gr.restrict (.refl _) l (fun _ m=>r.gr.g.vertices _ (l.subset m)),
      r.th,fun _ m=>r.sh _ (l.subset m),fun _ b _ c=>r.gp _ (l.subset b) _ (l.subset c),r.bx⟩
  refine ⟨⟨s,L,x,y,w,U,F⟩,⟨raw,u,fun _ m=>f _ (l.subset m),i⟩,a,?_⟩
  intro d m P hP
  have v:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (debit l _)) (h d m _ hP)
  rw [Nat.mul_assoc] at v
  exact Nat.lt_of_not_ge fun g=>Nat.not_le_of_lt v
    (Nat.le_trans z (Nat.le_trans u (Nat.mul_le_mul_left _ g)))

end
end Aperture101.Motion

import ApertureTonic101
import HolonomyWindows101
/- Pay for unrelated coefficient cuts independently on each of A, B and C. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

def trio (t:List (Quad V)) (Z:Quad V→K×K) (k:Nat)
    (L₁ L₂ L₃:List (Quad V→Prop)) (e:Quad V) :=
  keeper t Z k L₁ L₂ e ∧ ¬damaged t Quad.c (ordinal t Z Quad.c) k L₃ e

theorem trio_floor (g:Raw s t x y Z R) (k:Nat)
    (p₁:∀P∈L₁,Ordered t Quad.a (ordinal t Z Quad.a) P)
    (p₂:∀P∈L₂,Ordered t Quad.b (ordinal t Z Quad.b) P)
    (p₃:∀P∈L₃,Ordered t Quad.c (ordinal t Z Quad.c) P)
    (u₁:L₁.length≤h) (u₂:L₂.length≤h) (u₃:L₃.length≤h)
    (n:s.length^2≤D*t.length) (m:4*D*h*(2*k+1)≤s.length):
    s.length^2≤(4*D)*(part t (trio t Z k L₁ L₂ L₃)).length:=by
  have b₁:=sheltered g.gr k (ordClear g.gr g.sh (slot:=Quad.a) (fun _=>.inl rfl))
    (ordClear g.gr g.sh (slot:=Quad.b) (fun _=>.inr (.inl rfl))) p₁ p₂ u₁ u₂ n m
  let C:=damaged t Quad.c (ordinal t Z Quad.c) k L₃
  have b₂:count t C ≤ h*(s.length*(2*k+1)):=Nat.le_trans
    (damage_bill s k g.gr.nd (fun _ f=>(g.gr.g.vertices _ f).2.2.1)
      (ordClear g.gr g.sh (fun _=>.inr (.inr (.inl rfl)))) p₃) (Nat.mul_le_mul_right _ u₃)
  have a:= Radar.count_union (p:=keeper t Z k L₁ L₂) (q:=C) (w:=trio t Z k L₁ L₂ L₃) t
    (fun _ _=>by unfold trio C;grind)
  have l:=Nat.le_trans b₁ (Nat.mul_le_mul_left _ (Nat.le_trans a
    (Nat.add_le_add_right b₂ _)))
  have c₀:=Nat.mul_le_mul_right s.length m
  rw [Nat.pow_two] at l ⊢
  grind

def Single (t:List (Quad V)) (q:Quad V→V) (L:List (Quad V→Prop)) :=
  ∀e∈t,∀f∈t,q e=q f→together L e f

def pane (D:Nat):=6144*(4*D)

theorem triad (cg:Cages V K) (g:Raw s t x y Z R) (o:serial t w Z)
    (l₁:Informs t Quad.a w h L₁) (l₂:Informs t Quad.b w h L₂)
    (l₃:Informs t Quad.c w h L₃)
    (n:s.length^2≤D*t.length) (b:16≤m) (j:m≤s.length)
    (k:4*D*h*(2*(16*m)+1)≤s.length):
    ∃(U:List V) (F:List (Quad V)),U.Sublist s ∧ F.Sublist t ∧ Raw U F x y Z R ∧
      m^2≤24*(4*D)*U.length^2 ∧ U.length^2≤pane D*F.length ∧
      Single F Quad.a L₁ ∧ Single F Quad.b L₂ ∧ Single F Quad.c L₃:=by
  obtain ⟨A,la,pa,ia⟩:=classified l₁ o
  obtain ⟨B,lb,pb,ib⟩:=classified l₂ o
  obtain ⟨C,lc,pc,ic⟩:=classified l₃ o
  have floor:=trio_floor g (16*m) pa pb pc la lb lc n k
  let V':=part t (trio t Z (16*m) A B C)
  have vt:V'.Sublist t:=List.filter_sublist
  have g':=g.restrict vt
  obtain ⟨U,F,r,z,gr,th,sz,u,v,out⟩:= cg g'.gr g'.th g'.sh floor b j
  have sub:=z.trans vt
  have a : ∀e:Quad V,(convert e).Uses e.a:=fun _=>.inl rfl
  have e : ∀e:Quad V,(convert e).Uses e.b:=fun _=>.inr (.inl rfl)
  have c : ∀e:Quad V,(convert e).Uses e.c:=fun _=>.inr (.inr (.inl rfl))
  refine ⟨U,F,r,sub,⟨gr,th,fun _ i=>g.sh _ (sub.subset i),
    fun _ i _ h=>g.gp _ (sub.subset i) _ (sub.subset h),fun _ i=>g.bx _ (r.subset i)⟩,
    u,v,?_,?_,?_⟩
  · intro e he f hf q
    have i:=interval_bound g.gr g.sh a (sides g.gr).1 sub out he hf q
    have j:=interval_bound g.gr g.sh a (sides g.gr).1 sub out hf he q.symm
    exact ia _ (sub.subset he) _ (sub.subset hf) q
      (consistent (mem.mp (z.subset he)).2.1.1 (sub.subset hf) q ⟨by omega,by omega⟩)
  · intro p he f hf q
    have i:=interval_bound g.gr g.sh e (sides g.gr).2.1 sub out he hf q
    have j:=interval_bound g.gr g.sh e (sides g.gr).2.1 sub out hf he q.symm
    exact ib _ (sub.subset he) _ (sub.subset hf) q
      (consistent (mem.mp (z.subset he)).2.1.2 (sub.subset hf) q ⟨by omega,by omega⟩)
  intro p he f hf q
  have pair : ∀p∈t,∀z∈t,p.c=z.c→p.a=z.a→p=z:=fun _ m _ n l h=>(sides g.gr).1 _ m _ n h l
  have i:=intervalA g.gr g.sh c pair sub out he hf q
  have j:=intervalA g.gr g.sh c pair sub out hf he q.symm
  exact ic _ (sub.subset he) _ (sub.subset hf) q
    (consistent (mem.mp (z.subset he)).2.2 (sub.subset hf) q ⟨by omega,by omega⟩)

end
end Aperture101.Glint

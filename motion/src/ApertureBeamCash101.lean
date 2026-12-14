import ApertureBeamRelative101
/- A single subfield-valued projection suffices in place of a full vector chart. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

variable {G₀:(V→K)→Prop} {J₀:V→V→K} {s₀:List V} {Z₀:V→K} {π:Trace.Map S}
variable {A₁:V→V→K} {P₀:(V→K)→Prop}

structure Cash (t:List (Quad V)) (X Z:V→K) (S:K→Prop):Prop where
  tagged:Tagged t X Z S
  diff:∀e∈t,X e.b-X e.a≠0

theorem Cash.sub (h:Cash t X Z S) (m:t₁⊆t) : Cash t₁ X Z S:=
  ⟨⟨h.tagged.1,fun _ e=>h.tagged.2 _ (m e)⟩,fun _ e=>h.diff _ (m e)⟩

theorem Cash.transfer (a:Cash t X Z S) (d:Scalar t X f) (π:Trace.Map S):
    Scalar t X (fun i=>(Z i)⁻¹*π.get (Z i*f i)):=by
  have y:=(interpolate a.tagged.1 a.diff).mp d
  apply (interpolate a.tagged.1 a.diff).mpr
  intro e m i
  have k:=congrArg π.get (y e m i)
  have clean:∀p,Z p*((Z p)⁻¹*π.get (Z p*f p))=π.get (Z p*f p):=by
    intro p
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (a.tagged.1 p),Semiring.one_mul]
  simp only [clean]
  have i₁:S (charge X Z (name i e) e.a e.b):=a.tagged.2 e m i .A .B
  have i₂:S (charge X Z (name i e) e.b e.a):=a.tagged.2 e m i .B .A
  dsimp only at k
  rw [π.add,π.mul i₁,π.mul i₂] at k
  exact k

theorem Cash.column (a:Cash t X Z S) (b:Base S) (r:Image s t X l Z₁ u L)
    (m:q∈u) (i:p∈s) : S (phase Z₁ Z p q*L q p):=by
  let c:=Z₁ q*(Z q)⁻¹
  let g:=fun p=>c*((Z₁ p)⁻¹*L q p)
  have k:Scalar t X g:=(Array101.Harp.scalar t X).mul (r.columns q m) c
  obtain ⟨π,e,w⟩:=Trace.project b (show (1:K)≠0 by grind)
  have d:=a.transfer k π
  have result:∀i∈u,(Z i)⁻¹*π.get (Z i*g i)=g i:=by
    intro i h
    have j:S (Z i*g i):=by
      unfold g
      rw [r.eye q m i h]
      unfold atom
      split
      · next h=>
        subst i
        have k:=a.tagged.1 q
        have n:=r.nonzero q
        have m:Z q*(c*((Z₁ q)⁻¹*1))=1:=by unfold c;grind
        rw [m];exact b.one
      · rw [Semiring.mul_zero,Semiring.mul_zero,Semiring.mul_zero]
        exact b.zero
    have y:=π.mul j 1
    rw [Semiring.mul_one,w,Semiring.mul_one] at y
    rw [y,←Semiring.mul_assoc,Field.inv_mul_cancel (a.tagged.1 i),Semiring.one_mul]
  have c₀:=r.key _ ((Array101.Harp.scalar t X).erase d k 1)
    (fun p m=>by change (Z p)⁻¹*π.get (Z p*g p)-1*g p=0;rw [result p m];grind only) p i
  change (Z p)⁻¹*π.get (Z p*g p)-1*g p=0 at c₀
  have nz:=a.tagged.1 p
  have eq:π.get (Z p*g p)=Z p*g p:=by grind
  have h₀:phase Z₁ Z p q*L q p=Z p*g p:=by unfold phase g c;grind only
  rw [h₀,←eq]
  exact e _


section Ordered
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem beyond (b:Base S) (l:List K):∃x,S x ∧ 0<x ∧ ∀p∈l,S p→p<x:=by
  induction l with
  | nil=>exact ⟨1,b.one,by grind,by simp⟩
  | cons p l ih=>
    obtain ⟨x,h,g,k⟩:=ih
    by_cases c:S p ∧ x≤p
    · refine ⟨p+1,b.add c.1 b.one,by grind,?_⟩
      intro q i n
      rcases List.mem_cons.mp i with rfl|u
      · grind
      have :=k _ u n
      grind
    refine ⟨x,h,g,?_⟩
    intro q i n
    rcases List.mem_cons.mp i with rfl|u
    · grind
    exact k _ u n

theorem safe_map (b:Base S) (h:∀p,Z p≠0) (s:List V) :
    ∃π:Trace.Map S,(∀i,S (π.get i)) ∧ ∀p∈s,π.get (Z p)≠0:=by
  induction s with
  | nil=>
    obtain ⟨π,h,_⟩:=Trace.project b (show (1:K)≠0 by grind)
    exact ⟨_,h,by simp⟩
  | cons p s ih=>
    obtain ⟨π,d,v⟩:=ih
    by_cases j:π.get (Z p)=0
    · obtain ⟨σ,r,k⟩:=Trace.project b (h p)
      let val:=fun q=>π.get (Z q)*(σ.get (Z q))⁻¹
      obtain ⟨a,w,g,t⟩:=beyond b (s.map val)
      refine ⟨π.diff (Trace.Map.times a σ),fun i=>b.sub (d i) (b.mul w (r i)),?_⟩
      intro q i
      change π.get (Z q)-a*σ.get (Z q)≠0
      rcases List.mem_cons.mp i with rfl|u
      · grind
      have hp:=v q u
      by_cases y:σ.get (Z q)=0
      · grind
      have z:=t _ (List.mem_map_of_mem u (f:=val)) (b.mul (d _) (b.inv (r _) y))
      intro e
      have neq:val q≠a:=by grind
      exact neq (by unfold val;grind)
    exact ⟨_,d,fun q i=>(List.mem_cons.mp i).elim (fun e=>e ▸ j) (v q)⟩

theorem Cash.realize (a:Cash t X Z S) (b:Base S) (s:List V) :
    ∃f,Scalar t X f ∧ (∀p,S (Z p*f p)) ∧ ∀p∈s,Z p*f p≠0:=by
  obtain ⟨π,h,g⟩:=safe_map b a.tagged.1 s
  have j:=a.transfer (scalar_one t X) π
  refine ⟨_,j,fun p=>?_,fun p m=>?_⟩
  · rw [←Semiring.mul_assoc,Field.mul_inv_cancel (a.tagged.1 p),Semiring.one_mul]
    exact h _
  · rw [←Semiring.mul_assoc,Field.mul_inv_cancel (a.tagged.1 p),Semiring.one_mul,Semiring.mul_one]
    exact g p m
end Ordered
end Beacon
end
end Aperture101.Motion

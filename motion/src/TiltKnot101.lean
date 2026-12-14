import TiltUnit101
namespace Array101.Tilt
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] 
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}

variable {h:V} {u₀:V}

def ratioAt (x y:V→K) (u u₀ v:V):K :=
  if x u=x v then (y u₀-y v)*(y u-y v)⁻¹ else (x u₀-x v)*(x u-x v)⁻¹

theorem meet (g:FrameGraph s t (point x y)) (m:u∈s) (n:u₀∈s) (a:u≠u₀)
    (p₀:Lift x y μ p q u) (p₁:Lift x y μ p r u₀) (p₂:Lift x y μ q r v):
    orient3 (point x y v) (point x y u) (point x y u₀)=0 ∧
    μ q-μ p=(μ r-μ p)*ratioAt x y u u₀ v:=by
  have x₀:(μ q-μ p)*(x u-x v)=(μ r-μ p)*(x u₀-x v):=by
    have A:=p₀.dx;have B:=p₁.dx;have C:=p₂.dx;grind
  have y₀:(μ q-μ p)*(y u-y v)=(μ r-μ p)*(y u₀-y v):=by
    have A:=p₀.dy;have B:=p₁.dy;have C:=p₂.dy;grind
  have n₀:=p₀.side;have n₁:=p₁.side
  constructor
  · rw [coord_expr]
    have o:(μ q-μ p)*(x v*(y u-y u₀)-y v*(x u-x u₀)+(x u*y u₀-x u₀*y u))=0:=by
      grind
    grind
  · unfold ratioAt
    by_cases t:x u=x v
    · rw [if_pos t]
      have b:y u≠y v:=by
        intro q
        have z:x u=x u₀:=by
          have w:(μ r-μ p)*(x u₀-x v)=0:=by grind
          grind
        have z':y u=y u₀:=by
          have w:(μ r-μ p)*(y u₀-y v)=0:=by grind
          grind
        exact a (real_pair g m n z z')
      have s:=Field.mul_inv_cancel (show y u-y v ≠ 0 by grind)
      grind
    rw [if_neg t]
    have s:=Field.mul_inv_cancel (show x u-x v ≠ 0 by grind)
    grind

def menu (s:List V) (x y:V→K) (u₀ u:V):List K :=
  (select s (fun v=>orient3 (point x y v) (point x y u) (point x y u₀)=0)).map
    (ratioAt x y u u₀)

theorem menu_size (q:ThinLines s (point x y)) (m:u∈s) (n:u₀∈s) (a:u≠u₀):
    (menu s x y u₀ u).length≤4:=by
  have r:=q _ m _ n a
  rw [pop_filter] at r
  rw [menu,List.length_map]
  exact r

def factor (t:List (Quad V)) (a c j:Quad V→V) (u₀:V) (μ:V→K) (p:V):K :=
  if q:∃f∈t,a f=p ∧ j f=u₀ then μ (c (Classical.choose q))-μ p else 1

theorem factor_at (d:OrderCut.Clear t a j) (m:f∈t) (p₀:a f=p) (i:j f=u₀):
    factor t a c j u₀ μ p=μ (c f)-μ p:=by
  have q:∃r∈t,a r=p ∧ j r=u₀:=⟨f,m,p₀,i⟩
  rw [factor,dif_pos q]
  obtain ⟨u,l,b⟩:=Classical.choose_spec q
  rw [d _ u f m (l.trans p₀.symm) (b.trans i.symm)]

end
end Array101.Tilt
#print axioms Array101.Tilt.meet

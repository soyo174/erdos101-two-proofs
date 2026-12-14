import ApertureRock101
/- Polynomial pullback through the four linear lifts; the ambient seven variables are free unless all columns are planar. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}

abbrev Lens (K:Type):=Register (Fin 4)→K

def read (z:Lens K) (b:Bool):=
  z (.inl (3,b))-z (.inl (0,true))*z (.inl (2,b))+z (.inl (0,false))*z (.inl (1,b))

def stain (n:Nat) (f:ChartCoef K) (z:Lens K):=
  script n f [read z true,read z false,z (.inr (some true)),z (.inr (some false)),
    z (.inr none),z (.inl (0,true)),z (.inl (0,false))]

theorem tint_list (n:Nat) (f:ChartCoef K) (l:List ((I→K)→K)) (h:∀g∈l,Tint 2 g):
    Tint (l.length*(n*2)) (fun z=>script n f (l.map (fun g=>g z))):=by
  induction l generalizing f with
  | nil =>
    simp only [List.map_nil,script]
    exact Tint.lit _
  | cons g l ih =>
    simp only [List.map_cons,script,List.length_cons,Nat.succ_mul]
    refine Tint.fiber (c₁:=fun i z=>script n (fun r=>f (i::r)) (l.map fun g=>g z)) ?_
      (h g (.head _))
    exact fun i _=>ih _ (fun u t=>h _ (.tail _ t))

theorem tint_read (b:Bool):Tint 2 (fun z:Lens K=>read z b):=by
  unfold read
  exact Tint.sum (Tint.sub ((Tint.coord _).raise (by decide))
    ((Tint.coord _).mul (Tint.coord _))) ((Tint.coord _).mul (Tint.coord _))

theorem tint_stain (n:Nat) (f:ChartCoef K):Tint (7*(n*2)) (stain n f):=by
  apply tint_list n f [fun z:Lens K=>read z true,fun z=>read z false,fun z=>z (.inr (some true)),
      fun z=>z (.inr (some false)),fun z=>z (.inr none),fun z=>z (.inl (0,true)),
      fun z=>z (.inl (0,false))]
  intro g h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tint_read _
  · exact tint_read _
  all_goals exact (Tint.coord _).raise (by decide)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem narrow (p₁:affineRows X σ Z 1 0 p) (q₁:affineRows X σ Z 0 1 q)
    (l₁:affineRows X σ Z 0 0 ℓ) (head:∀i,Y i=Z i 0) (n:ℓ 0=1)
    (h:Active m 7 f)
    (eq:∀A B,affineRows X σ Z 1 0 A→affineRows X σ Z 0 1 B→
      ∀a b c:K,stain m f (rack3 A B a b c)=0):
    all_points σ X Y Z:=by
  apply Classical.byContradiction; intro np
  obtain ⟨ρ,hρ,qρ,fρ⟩:=variation p₁ q₁ l₁ head n np
  obtain ⟨u,v,c,d,z,s,t,nf,ne⟩:=awake h fρ
  obtain ⟨A,B,hA,hB,eA,eB,eu,ev⟩:=planes p₁ q₁ l₁ n qρ hρ s t ne u v
  have a:=eq _ _ hA hB z d c
  change script m f [A 3-A 0*A 2+B 0*A 1,B 3-A 0*B 2+B 0*B 1,c,d,z,A 0,B 0]=0 at a
  rw [eA,eB,eu,ev] at a
  exact nf a

end Mast

end
end Aperture101.Motion

import ApertureFoyerTrace101
/- Rank on the restricted trace space suffices. No lower bound on any determinant in a moving ambient basis is used. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}

open Beacon (rename renamed)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Z₁:I→K} {W₁:Quad I→K×K} {u₀:I}
open Aperture101.Burst.Meter (Gauge)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {P:(V→K)→Prop} {G:List V} {f g:V→K}
variable {A:Ultra} {ss:Nat→List I} {tt:Nat→List (Quad I)} {ρρ:Nat→V→I}
  {XX YY YY₀:Nat→I→K} {WW WW₀:Nat→Quad I→K×K} {rR dd:Nat→K}

def Enough (s:List V) (P:(V→K)→Prop) (d:Nat):Prop:=
  ∀G:List V,Key P s G→d≤G.length

theorem Enough.column (a:Space P) (j:P (fun _=>0)) (p:∀f,P f→Scalar t X f)
    (e:Enough s P (depth s t X)) (hz:Scalar t X Z):
    ∃g,P g ∧ ∀i∈s,g i=Z i:=by
  apply Classical.byContradiction
  intro no
  have u (f:V→K) (hf:P f) (c:K)
      (h:Dark (hub s t X) (fun i=>f i-c*Z i)):c=0:=by
    apply Classical.byContradiction
    intro nz
    apply no
    refine ⟨_,a.mul hf c⁻¹,?_⟩
    have q:=pins s t X _ ((Array101.Harp.scalar t X).erase (p _ hf) hz c) h
    intro i hi
    have k:=q _ hi
    simp only at k ⊢
    grind
  obtain ⟨G,g,m⟩:=Array101.Chime.exchange Z a j u
  have sm:=e G (fun f h v=>pins s t X _ (p _ h) (m f h v))
  unfold depth at sm
  omega

theorem Proto.units (q:Enough s (Proto A s ρρ tt XX) (depth s t X))
    (h:Reads A s (fun n=>XX n ∘ ρρ n) X) (r:Ridge.Hull.Chart s t X Y W)
    (sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n)) (dp:0<δ):
    A.p (fun n=>Spike (Scalar (tt n) (XX n)) ((hub s t X).map (ρρ n)) δ):=by
  let F:=hub s t X
  let test:=fun n p=>∃z,Scalar (tt n) (XX n) z ∧ Box δ (z (ρρ n p)-1) ∧
      ∀j∈F,j≠p→Box δ (z (ρρ n j))
  have unit (p:V) (m:p∈F):A.p (fun n=>test n p):=by
    obtain ⟨i,_,f,hf,one,off⟩:=pivot r.1 m
    obtain ⟨g,⟨zz,v,z⟩,eq⟩:=q.column (Proto.space _ _ _ _ _) (Proto.zero _ _ _ _ _)
      (fun _ b=>b.scalar h r sub) hf
    have old:A.p (fun n=>∀j∈F,Box δ (zz n (ρρ n j)-f j)):=by
      apply A.every F (fun n j=>Box δ (zz n (ρρ n j)-f j))
      intro j u
      have b:=hub_sub (X:=X) r.1 u
      rw [←eq _ b]
      exact z _ b _ dp
    apply A.more (A.both v old)
    rintro n ⟨w,x⟩
    refine ⟨_,w,?_,?_⟩
    · exact one ▸ x _ m
    intro j u b
    have l:=x _ u
    rw [off _ u b,show zz n (ρρ n j)-0=zz n (ρρ n j) by grind] at l
    exact l
  apply A.more (A.every F test unit)
  intro n a p m
  obtain ⟨i,j,rfl⟩:=List.mem_map.mp m
  obtain ⟨z,u,w,b⟩:=a _ j
  refine ⟨_,u,w,?_⟩
  intro q v e
  obtain ⟨k,l,rfl⟩:=List.mem_map.mp v
  exact b _ l (fun h=>e (congrArg _ h))

end Foyer
end
end Aperture101.Motion

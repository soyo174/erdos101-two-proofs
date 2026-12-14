import ApertureFoyerSplice101
/- Linear traces of genuine mother columns on one fixed child. The rest of each mother's labels and all vertically normalized diameters may vary. -/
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

def Reads (A:Ultra) (s:List V) (XX:Nat→V→K) (X:V→K):Prop:=
  ∀p∈s,Follows A (fun n=>XX n p) (X p)

def Proto (A:Ultra) (s:List V) (ρρ:Nat→V→I) (tt:Nat→List (Quad I)) (XX:Nat→I→K) (f:V→K):Prop:=
  ∃zz:Nat→I→K,A.p (fun n=>Scalar (tt n) (XX n) (zz n)) ∧ Reads A s (fun n=>zz n ∘ ρρ n) f

theorem Proto.space (A:Ultra) (s:List V) (ρρ:Nat→V→I) (tt:Nat→List (Quad I)) (XX:Nat→I→K):
    Space (Proto A s ρρ tt XX):=by
  constructor
  · rintro f ⟨ff,k,j⟩ c
    refine ⟨fun n p=>c*ff n p,A.more k (fun _ h=>(Array101.Harp.scalar _ _).mul h c),?_⟩
    exact fun i m=>(Follows.fixed A c).prod (j i m)
  rintro f g ⟨ff,k,j⟩ ⟨gg,k',j'⟩ c
  refine ⟨fun n p=>ff n p-c*gg n p,A.more (A.both k k')
    (fun _ h=>(Array101.Harp.scalar _ _).erase h.1 h.2 c),?_⟩
  exact fun i m=>(j i m).sub ((Follows.fixed A c).prod (j' i m))

theorem Proto.zero (A:Ultra) (s:List V) (ρρ:Nat→V→I) (tt:Nat→List (Quad I)) (XX:Nat→I→K):
    Proto A s ρρ tt XX (fun _=>0):=by
  refine ⟨fun _ _=>0,A.all ?_,fun _ _=>Follows.fixed A _⟩
  exact fun _=>⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩

theorem Proto.row (b:Proto A s ρρ tt XX f) (h:Reads A s (fun n=>XX n ∘ ρρ n) X)
    (r:Seen s t) (sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n)) (m:e∈t) (i:Role):
    (f (name i e)-f e.a)*(X e.b-X e.a)=(f e.b-f e.a)*(X (name i e)-X e.a):=by
  obtain ⟨zz,w,z⟩:=b
  have a:e.a∈s:=r e m .A
  have j:e.b∈s:=r e m .B
  have k:=r e m i
  apply same_limit (((z _ k).sub (z _ a)).prod ((h _ j).sub (h _ a)))
    (((z _ j).sub (z _ a)).prod ((h _ k).sub (h _ a)))
  apply (agree_iff A _ _).mpr
  apply A.more (A.both w sub)
  rintro n ⟨z,v⟩
  obtain ⟨S,T,u⟩:=pull_scalar v z
  have a:=u _ m .A
  have j:=u _ m .B
  have l:=u _ m i
  simp only [name] at a j
  grind only

theorem Proto.scalar (b:Proto A s ρρ tt XX f) (h:Reads A s (fun n=>XX n ∘ ρρ n) X)
    (r:Ridge.Hull.Chart s t X Y W) (sub:A.p (fun n=>t.map (rename (ρρ n))⊆tt n)):Scalar t X f:=by
  let u:=fun e:Quad V=>(f e.b-f e.a)*(X e.b-X e.a)⁻¹
  refine ⟨u,fun e=>f e.a-u e*X e.a,?_⟩
  intro e m i
  have q:=b.row h r.1 sub m i
  have g:=Field.mul_inv_cancel (Ridge.Hull.distinct r.2.1 m)
  unfold u
  grind only

end Foyer
end
end Aperture101.Motion

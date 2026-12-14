import ApertureHullFix101
/- Any all-unrolled incidence table admits a simultaneous algebraic homogeneous normalization of every marked interpolation relation. -/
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

def Ground (K:Type) [Field K]:K→Prop:=Gen (fun _=>False) []
def Algebraic (K:Type) [Field K]:K→Prop:=Dep (Ground K)

def Ratio (X:V→K) (a b c:V):K:=(X a-X c)*(X b-X c)⁻¹
def charge (X Z:V→K) (a b c:V):K:=Ratio X a b c*(Z a*(Z b)⁻¹)

def Tagged (t:List (Quad V)) (X Z:V→K) (Φ:K→Prop):Prop:=
  (∀p,Z p≠0) ∧ ∀e∈t,∀i j k:Role,Φ (charge X Z (name i e) (name j e) (name k e))

def Priced (G:Pen K→V→K) (i j:V) (c:K):Prop:=
  c≠0 ∧ ∀D:Pen K,D c=c*(G D i-G D j)
def Lane (G:Pen K→V→K) (i j:V):Prop:=∃c, Priced G i j c

theorem nonvanish (h:x≠0) (i:y≠0): x*y⁻¹≠0:=by
  have:=Field.inv_mul_cancel i;grind

theorem deriv_inverse (D:Pen K) (e:D x=x*a):D x⁻¹=x⁻¹*(-a):=by
  by_cases q:x=0
  · rw [q,Field.inv_zero,D.zero];grind
  have g:=Field.inv_mul_cancel q
  have f:=congrArg D.fn g
  rw [D.mul,D.one,e] at f
  grind only

theorem Priced.link (h:Priced G p q x) (i:Priced G q f y):Priced G p f (x*y):=by
  refine ⟨by have:=h.1;have:=i.1;grind,?_⟩
  intro D
  rw [D.mul,h.2 D,i.2 D];grind only

theorem Priced.back (h:Priced G p q x):Priced G q p x⁻¹:=by
  have:=Field.inv_mul_cancel h.1
  refine ⟨by grind,?_⟩
  intro D;rw [deriv_inverse D (h.2 D)];grind only

theorem Lane.refl (G:Pen K→V→K) (p:V): Lane G p p:=
  ⟨1,by grind,fun D=>by rw [D.one];grind⟩
theorem Lane.rev (h:Lane G p q):Lane G q p:=by
  obtain ⟨_,l⟩:=h;exact ⟨_,l.back⟩
theorem Lane.trans (h:Lane G p q) (i:Lane G q f):Lane G p f:=by
  obtain ⟨_,l⟩:=h;obtain ⟨_,m⟩:=i;exact ⟨_,l.link m⟩

def root (G:Pen K→V→K) (p:V):V:=choose (show ∃q,Lane G p q from ⟨p,.refl G p⟩)

theorem reaches (G:Pen K→V→K) (p:V):Lane G p (root G p):=
  choose_spec (show ∃q,Lane G p q from ⟨p,.refl G p⟩)

omit [Field K] in
theorem same_choice {u v:V→Prop} (h:u=v) (a:∃i,u i) (b:∃i,v i):choose a=choose b:=by
  cases h;rfl

theorem same (h:Lane G p q):root G p=root G q:=by
  unfold root
  apply same_choice
  funext i
  exact propext ⟨fun l=>h.rev.trans l,fun l=>h.trans l⟩

def weight (G:Pen K→V→K) (p:V):K:=(choose (reaches G p))⁻¹

theorem cost (G:Pen K→V→K) (p:V):Priced G (root G p) p (weight G p):=
  (choose_spec (reaches G p)).back

theorem tagged (ch:Unramified K)
    (h:∀D:Pen K,priced t X (fun p=>D (X p)) (G D)):
    Tagged t X (weight G) (Algebraic K):=by
  refine ⟨fun i=>(cost G i).1,?_⟩
  intro e m i j k
  let a:=name i e
  let b:=name j e
  let c:=name k e
  have z:∀D:Pen K,D (Ratio X a b c)=Ratio X a b c*(G D a-G D b):=by
    intro D
    obtain ⟨u,x₀⟩:=h D e m
    have a₀:D (X a-X c)=(X a-X c)*(u+G D a+G D c):=by rw [D.sub];exact x₀ i k
    have b₀:D (X b-X c)=(X b-X c)*(u+G D b+G D c):=by rw [D.sub];exact x₀ j k
    unfold Ratio
    rw [D.mul,a₀,deriv_inverse D b₀];grind only
  apply Know.dep ch (Gen.base _ _)
  intro D _
  change D (Ratio X a b c*(weight G a*(weight G b)⁻¹))=0
  rw [D.mul,z,D.mul,(cost G a).2 D,deriv_inverse D ((cost G b).2 D)]
  by_cases u:Ratio X a b c=0
  · rw [u];grind only
  have w:=same (show Lane G a b from ⟨_,u,z⟩)
  rw [w];grind only

theorem coordinate (D:Pen K) (g:Shines t X Y W):
    Fits t X W ⟨fun i=>D (X i),fun i=>D (Y i)⟩:=by
  refine ⟨fun e=>(D (W e).1,D (W e).2),?_⟩
  intro e m i
  dsimp
  rw [shine g m i,D.add,D.mul]
  grind only

theorem algebraic (ch:Unramified K) (g:Shines t X Y W) (h:Full t X Y W):
    ∃Z:V→K, Tagged t X Z (Algebraic K):=by
  have q:∀D:Pen K,∃z,priced t X (fun i=>D (X i)) z:=fun D=>
    unrolled.priced (show unrolled t X Y (fun i=>D (X i)) (fun i=>D (Y i)) from
      h _ (coordinate D g))
  exact ⟨_,tagged (G:=fun D=>choose (q D)) ch (fun D=>choose_spec (q D))⟩

end Beacon
end
end Aperture101.Motion

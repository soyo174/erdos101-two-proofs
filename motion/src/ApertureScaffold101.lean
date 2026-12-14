import ApertureMooring101
/- Homogeneous motions are precisely the additively priced ones; their closed gain derivatives vanish. -/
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

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

variable {f₃ g₃:(ι→K)→K} {g₂:(ι→K)→(κ→K)→K}
    {ψ:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ':Type} {sk:(Fin m×Bool→K)→K} {Y₁ Y₂:Fin (m+1)→K}

variable {A₂:Trio→(ι→K)→K} {H₂:Trio→(Fin m×Bool→K)→K} {j₂:Trio} {c₂:Trio→K} {b₀:Role→K}

variable {f₄ g₄:ChartCoef K} {ℓ₀:List (Fin m×Bool)} {ℓ₂:List (ι⊕Role)}
  {v₀:Nat→(ι→K)→K}

variable {F₁:(Fin m→K)→K} {x₁ y₁:Fin m→K} {q₁:Nat}

variable {p₁:(Register (Fin m)→K)→K} {C₁ D₁:Quad V→Fin m→K}
  {Ξ:(Fin m→K)→Prop} {Z₁:V→Fin q₁→K} {ell₁ μ₁:Fin q₁→K}
  {Y₃:Fin (m+1)→K} {w₁:Fin q₁→(Fin (m+1)→K)→K}

variable {C₂ D₂:Quad V→Fin q₁→K} {p₂:(Register (Fin q₁)→K)→K}
    {U₂:Register (Fin m)→K} {e₂:Quad V}

open Sundial (Grad stays approaching)
variable {a₃ b₃:Fin q₁} {P₃ Q₃ R₃:(Fin q₁→K)→K} {O₃ P₄ Q₄:Fin q₁→K}
  {U₃ V₃ T₃:(Fin q₁→K)→(Fin q₁→K)→K}
  {L₀:List ((Fin q₁→K)→K)}

variable {F₃ G₃ H₃:(ι→K)→K} {O₄ X₄ Z₄:ι→K} {b₄:ι}
    {S₃ T₄:V→K}
open Array101.Harp (Scalar)

variable {F₅:V→K}

def priced (t:List (Quad V)) (g U z:V→K):Prop:=
  ∀e∈t,∃m:K,∀i j:Role,
  U (name i e)-U (name j e)=(g (name i e)-g (name j e))*(m+z (name i e)+z (name j e))

def reportDiff (x v:V→K) (p q:V):K:=(v p-v q)*(x p-x q)⁻¹

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem unrolled.priced (h:unrolled t g h S₃ T₄):∃z:V→K,Motion.priced t g S₃ z:=by
  obtain ⟨z,⟨A,B,u⟩,⟨C,D,v⟩,_⟩:=h
  refine ⟨z,?_⟩
  intro e m
  refine ⟨C e-B e,?_⟩
  intro i j
  have a:=v e m i
  have b:=v e m j
  have c:=u e m i
  have d:=u e m j
  dsimp only at a b
  grind

theorem priced.diff (p:priced t g S₃ F₅) (r:e'∈t) (i j k:Role)
    (u:g (name i e')≠g (name k e')) (v:g (name j e')≠g (name k e')):
    reportDiff g S₃ (name i e') (name k e')-reportDiff g S₃ (name j e') (name k e')=
      F₅ (name i e')-F₅ (name j e'):=by
  obtain ⟨_,b⟩:=p _ r
  unfold reportDiff
  rw [b i k,b j k]
  have c:=Field.mul_inv_cancel (show g (name i e')-g (name k e')≠0 by grind)
  have d:=Field.mul_inv_cancel (show g (name j e')-g (name k e')≠0 by grind)
  grind

theorem grant (h:∀p∈t,∃m b:K,∀i:Role,z₁ (name i p)=m*g (name i p)+b):Scalar t g z₁:=by
  refine ⟨fun e=>if j:e∈t then (h e j).choose else 0,
     fun e=>if j:e∈t then (h e j).choose_spec.choose else 0,?_⟩
  intro e k i
  dsimp only
  rw [dif_pos k,dif_pos k]
  exact (h e k).choose_spec.choose_spec i

theorem pricing_line {f u h:Role→K}
    (d:∀i j:Role,u i-u j=(f i-f j)*(x+h i+h j)) (ne:f .A-f .B≠0):
    ∃m b:K,∀i:Role,h i=m*f i+b:=by
  let m:=(h .A-h .B)*(f .A-f .B)⁻¹
  refine ⟨m,h .A-m*f .A,?_⟩
  intro i
  have k:=d i .A
  have l:=d i .B
  have e:=d .A .B
  have a:=Field.mul_inv_cancel ne
  unfold m
  grind

end algebra

theorem priced.unroll (r:Raw s t g h w' R) (p:priced t g S₃ F₅)
    (v:∀e∈t,swept g S₃ T₄ e (w' e).1):unrolled t g h S₃ T₄:=by
  have l:Scalar t g F₅:=by
    apply grant
    intro e k
    obtain ⟨c,q⟩:=p _ k
    apply pricing_line (f:=fun i=>g (name i e)) (u:=fun i=>S₃ (name i e))
      (h:=fun i=>F₅ (name i e)) q
    have a:g e.a+1≤g e.b:=(r.gp _ k _ k).1
    change g e.a-g e.b≠0
    grind
  refine ⟨F₅,l,?_⟩
  obtain ⟨A,B,q⟩:=l
  have h₀:Scalar t g (fun i=>S₃ i-g i*F₅ i):=by
    apply grant
    intro e m
    obtain ⟨c,u⟩:=p e m
    refine ⟨c+B e,S₃ e.a-g e.a*F₅ e.a-(c+B e)*g e.a,?_⟩
    intro i
    have d:=u i .A
    have b:=q e m .A
    have j:=q e m i
    change S₃ (name i e)-S₃ e.a= (g (name i e)-g e.a)*(c+F₅ (name i e)+F₅ e.a) at d
    change F₅ e.a=A e*g e.a+B e at b
    grind
  refine ⟨h₀,?_⟩
  obtain ⟨C,D,z⟩:=h₀
  apply grant
  intro e m
  obtain ⟨a,b,w⟩:=v e m
  refine ⟨a+(w' e).1*C e-(w' e).2*A e,b+(w' e).1*D e-(w' e).2*B e,?_⟩
  intro i
  have eq:h (name i e)=(w' e).1*g (name i e)+(w' e).2:=by
    apply r.sh _ m
    cases i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]
  have u:=w i
  have h:=z e m i
  have k:=q e m i
  dsimp only at h ⊢
  grind

/-- Directed scalar-gain edges. Each step uses one common auxiliary role at an actual mark. -/
def Track (t:List (Quad V)) (x U:V→K) (i j:V) (d:K):Prop:=
  ∃e∈t,∃a b c:Role,name a e=i ∧ name b e=j ∧ x i≠x (name c e) ∧ x j≠x (name c e) ∧
    d=reportDiff x U i (name c e)-reportDiff x U j (name c e)

inductive Route (t:List (Quad V)) (x U:V→K) :V→V→K→Prop where
 | stay (i:V) : Route t x U i i 0
 | tack {i j k:V} {a b:K}: Track t x U i j a→Route t x U j k b→Route t x U i k (a+b)

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem priced.telescopes {i j:V} (u:priced t g S₃ F₅) (p:Route t g S₃ i j x):
    x=F₅ i-F₅ j:=by
  induction p with
  | stay i=>grind
  | tack b _ ih=>
    obtain ⟨e,m,i,j,k,rfl,rfl,a,c,rfl⟩:=b
    rw [u.diff m i j k a c,ih]
    grind

theorem unrolled.closed {i:V} (u:unrolled t g h S₃ T₄) (p:Route t g S₃ i i x):x=0:=by
  obtain ⟨r,l⟩:=u.priced
  rw [l.telescopes p]
  grind

theorem unrolled.projective (u:unrolled t g h S₃ T₄)
    (l:∀z:V→K,Scalar t g z→planar s g h z):
    ∃a b c d e f m n:K,∀i∈s,S₃ i=xfield a c d m n (g i) (h i) ∧
      T₄ i=yfield b e f m n (g i) (h i):=by
  obtain ⟨z,x,y,w⟩:=u
  obtain ⟨r,m,n,k⟩:=l z x
  obtain ⟨a,b,c,p⟩:=l _ y
  obtain ⟨d,e,f,q⟩:=l _ w
  refine ⟨c,f,a+n,b,d,e+n,r,m,?_⟩
  intro i h
  have j:=k i h
  have u:=p i h
  have v:=q i h
  unfold xfield yfield
  dsimp only at u v
  grind

end algebra

end
end Aperture101.Motion

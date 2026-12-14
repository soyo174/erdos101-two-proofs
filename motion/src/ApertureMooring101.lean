import ApertureFlint101
/- The radial remainder of a rational motion is a scalar lift because the origin misses the physical lines. -/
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

/-- Lifting a projected velocity in homogeneous coordinates; the sign uses 
(x,y,1)+t·(U−λx,V−λy,−λ). -/
def unrolled (t:List (Quad V)) (x y U V₁:V→K):Prop:=
  ∃r:V→K,Scalar t x r ∧ Scalar t x (fun i=>U i-x i*r i) ∧ Scalar t x (fun i=>V₁ i-y i*r i)

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem scalar_affinePart (a:Paint n P₃ U₃) (b:Paint n R₃ T₃) (st:stacked t g Z₁ C₂ D₂)
    (o:Fin q₁→K):Scalar t g (fun i=>affinePart P₃ R₃ U₃ T₃ o (Z₁ i)):=by
  let h:=fun p=>(U₃ o p-T₃ o p*atlasVal P₃ R₃ o)*(R₃ o)⁻¹
  have l:Linear h:=by
    intro u v c;unfold h;rw [a.linear,b.linear];grind
  refine ⟨fun e=>h (C₂ e),fun e=>atlasVal P₃ R₃ o+h (fun j=>D₂ e j-o j),?_⟩
  intro e p i
  change atlasVal P₃ R₃ o+h (fun j=>Z₁ (name i e) j-o j)=
    h (C₂ e)*g (name i e)+(atlasVal P₃ R₃ o+h (fun j=>D₂ e j-o j))
  rw [←st.foot p i,show (fun j=>stroke (C₂ e) (D₂ e) (g (name i e)) j-o j)=
    (fun j=>D₂ e j-o j+g (name i e)*C₂ e j) by funext;unfold stroke;grind,l]
  grind

theorem reassemble {l m u:V→K} (ll:Scalar t g l) (ml:Scalar t g m)
    (eq:∀e∈t,∀o:Role,S₃ (name o e)=l (name o e)+(g (name o e)-x)*u (name o e))
    (eq':∀e∈t,∀o:Role,T₄ (name o e)=m (name o e)+(h (name o e)-y)*u (name o e))
    (sw:∀e∈t,swept g S₃ T₄ e (w' e).1)
    (sh:∀e∈t,∀i:Role,h (name i e)=(w' e).1*g (name i e)+(w' e).2)
    (off:∀e∈t,y≠(w' e).1*x+(w' e).2):unrolled t g h S₃ T₄:=by
  obtain ⟨A,B,p⟩:=ll
  obtain ⟨C,D,q⟩:=ml
  have h₀ (e:Quad V) (k:e∈t):∃c d:K,∀i:Role,u (name i e)=c*g (name i e)+d:=by
    obtain ⟨a,b,f⟩:=sw e k
    let r:=(w' e).1*x+(w' e).2-y
    have n:r≠0:=by have:=off e k;unfold r;grind
    refine ⟨(a-C e+(w' e).1*A e)*r⁻¹,(b-D e+(w' e).1*B e)*r⁻¹,?_⟩
    intro i
    have v:=f i
    rw [eq e k i,eq' e k i,p e k i,q e k i,sh e k i] at v
    have j:=Field.mul_inv_cancel n
    unfold r at *
    grind
  have h₁:Scalar t g u:=by
    let c:=fun e (a:e∈t)=>(h₀ e a).choose
    let d:=fun e (a:e∈t)=>(h₀ e a).choose_spec.choose
    refine ⟨fun e=>if h:e∈t then c e h else 0,fun e=>if h:e∈t then d e h else 0,?_⟩
    intro e k i
    dsimp only
    rw [dif_pos k,dif_pos k]
    exact (h₀ e k).choose_spec.choose_spec i
  refine ⟨u,h₁,?_⟩
  obtain ⟨E,F,z⟩:=h₁
  constructor
  · refine ⟨fun e=>A e-x*E e,fun e=>B e-x*F e,?_⟩
    intro e k i;dsimp only;rw [eq e k i,p e k i,z e k i];grind
  · refine ⟨fun e=>C e-y*E e,fun e=>D e-y*F e,?_⟩
    intro e k i;dsimp only;rw [eq' e k i,q e k i,z e k i];grind
end algebra

theorem EntireSweep.unroll (cp:Supremum K) (sw:EntireSweep b₃ g s Z₁ P₃ Q₃ R₃)
    (r:Raw s t g h w' R) (sz:5≤s.length) (st:stacked t g Z₁ C₂ D₂)
    (a:∀i∈s,Z₁ i a₃=g i) (b:∀i∈s,Z₁ i b₃=h i)
    (p:Tint n P₃) (q:Tint n Q₃) (z:Tint n R₃) (nz:∀i∈s,R₃ (Z₁ i)≠0)
    (sx:∀i∈s,S₃ i=atlasVal P₃ R₃ (Z₁ i)) (sy:∀i∈s,T₄ i=atlasVal Q₃ R₃ (Z₁ i))
    (l:∀e∈t,swept g S₃ T₄ e (w' e).1):unrolled t g h S₃ T₄:=by
  obtain ⟨i,m⟩:=List.exists_mem_of_ne_nil s (show s≠[] by intro eq;rw [eq] at sz;simp at sz)
  obtain ⟨o,H,v,n,u⟩:=clean_origin cp z r sz a b ⟨_,m,nz _ m⟩
  obtain ⟨f,p₀⟩:=p
  obtain ⟨j,q₀⟩:=q
  obtain ⟨k,z₀⟩:=z
  let U:=fun i=>affinePart P₃ R₃ f k o (Z₁ i)
  let base:=fun i=>(g i-o a₃)⁻¹*(S₃ i-U i)
  refine reassemble (x:=o a₃) (y:=o b₃) (u:=base)
    (scalar_affinePart p₀ z₀ st o) (scalar_affinePart q₀ z₀ st o) ?_ ?_ l ?_ u
  · intro e t i
    have k:=n _ (designate r.gr i _ t)
    have v:=Field.mul_inv_cancel (show g (name i e)-o a₃≠0 by grind)
    unfold base U
    grind
  · intro e t i
    have ii:=designate r.gr i _ t
    have g₀:Z₁ (name i e) a₃≠o a₃:=by rw [a _ ii];exact n _ ii
    have m₀:=sw.residue cp H (row_vertex _ ii a) g₀ v (nz _ ii) rfl p₀ q₀ z₀
    unfold sight at m₀
    rw [a _ ii,b _ ii,←sx _ ii,←sy _ ii] at m₀
    unfold base U
    grind
  · intro e p i
    apply r.sh _ p
    cases i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]

theorem rational_motion (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (n:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→Strong s t J→s.length^2≤D*t.length→
      ∀{q:Nat} {Z:V→Fin q→K} {C E:Quad V→Fin q→K} {a b:Fin q} {U V':V→K}
        {P Q H:(Fin q→K)→K},
      stacked t x Z C E→(∀i∈s,Z i a=x i)→(∀i∈s,Z i b=y i)→
      Tint n P→Tint n Q→Tint n H→(∀i∈s,H (Z i)≠0)→
      (∀i∈s,U i=atlasVal P H (Z i))→(∀i∈s,V' i=atlasVal Q H (Z i))→
      (∀e∈t,swept x U V' e (W e).1)→unrolled t x y U V':=by
  obtain ⟨N,p,f⟩:=blanket law cg bar cp rp jp dp 0 (gear n)
  refine ⟨N+5,by omega,?_⟩
  intro s t x y W l r j d q Z C E a b U V' P Q H st x₀ y₀ p₁ p₂ p₃ nz ux vy sw
  have v (e) (ep:e∈t):swept x (fun i=>atlasVal P H (Z i)) (fun i=>atlasVal Q H (Z i)) e (W e).1:=by
    obtain ⟨a,b,k⟩:=sw _ ep
    refine ⟨a,b,?_⟩
    intro o
    dsimp only
    rw [←ux _ (designate r.gr o _ ep),←vy _ (designate r.gr o _ ep)]
    exact k o
  have l₀:count t (fun e=>dialMotion P Q H b (audit 0 x C E e)=0)=t.length:=by
    unfold count
    rw [List.filter_eq_self.mpr (fun e he=>decide_eq_true (st.dial r he y₀ nz (v _ he)))]
  have main:EntireSweep b x s Z P Q H:=by
    intro u w hu hw a b c
    apply f (by omega) r j st (p₁.dial p₂ p₃ _) _ u w hu hw a b c
    rw [l₀]
    exact d
  exact main.unroll cp r (by omega) st x₀ y₀ p₁ p₂ p₃ nz ux vy sw

end
end Aperture101.Motion

import ApertureDuplex101
/- Recover lifted line parameters by two role positions and clear their common denominator. -/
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

theorem denominator {N:ι→(κ→K)→(κ'→K)→K} {D':(κ→K)→(κ'→K)→K}
    (v:Joined D') (t:∀i,Joined (N i)) (P:Paint n fn grd):
    ∃G:(κ→K)→(κ'→K)→K,Joined G ∧
      ∀a b c,(∀i,N i a b=D' a b*c i)→G a b=(D' a b)^n*fn c:=by
  induction P with
  | @lit n c=>exact ⟨_,(v.pow n).mul (.scalar c),fun _ _ _ _=>rfl⟩
  | sub _ _ a b=>
    obtain ⟨F,i,j⟩:=a
    obtain ⟨G,u,w⟩:=b
    refine ⟨_,i.sub u,?_⟩
    intro x y z q
    simp only [j _ _ _ q,w _ _ _ q]
    grind
  | ramp i _ a=>
    obtain ⟨F,p,r⟩:=a
    refine ⟨_,(t i).mul p,?_⟩
    intro x y z q
    simp only [q i,r _ _ _ q,Semiring.pow_succ]
    grind

def slit (x y:Fin (m+1)→K) := x 0-y 0

def spoke (i:Fin m×Bool) (x y:Fin (m+1)→K) :=
  if i.2 then x i.1.succ-y i.1.succ else x 0*y i.1.succ-y 0*x i.1.succ

def bundle (a b:Fin (m+1)→K) (i:Fin m×Bool) := if i.2 then a i.1.succ else b i.1.succ

def entered (c:Fin m×Bool→K) (x:K) : Fin (m+1)→K :=
  Fin.cases (motive:=fun _=>K) x (fun i=>c (i,true)*x+c (i,false))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem joined_at (c:Fin m×Bool→K) (x y:K) (i:Fin m×Bool):
    spoke i (entered c x) (entered c y)=slit (entered c x) (entered c y)*c i:=by
  rcases i with ⟨i,_|_⟩ <;>
    simp only [spoke,entered,Fin.cases_zero,Fin.cases_succ,slit] <;> simp <;> grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bundle_at (f:Frame s t g Y₀ J R)
    (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (u:e'∈t) (o j:Role) (i:Fin m×Bool):
    spoke i (Y₀ (name o e')) (Y₀ (name j e')) =
      slit (Y₀ (name o e')) (Y₀ (name j e'))*bundle (σ₀ e') (τ₀ e') i:=by
  have oj (o:Role) (i:Fin m): Y₀ (name o e') i.succ=
      σ₀ e' i.succ*g (name o e')+τ₀ e' i.succ:=l.lines i.succ (List.mem_finRange _) _ u o
  unfold spoke slit bundle
  split <;> simp only [f.first,oj] <;> grind

theorem coupled_slit : Joined (slit (K:=K) (m:=m)):=
  (Joined.lift₁ (Polished.coord _)).sub (.lift₂ (Polished.coord _))

theorem coupled_spoke (i:Fin m×Bool):Joined (spoke (K:=K) i):=by
  rcases i with ⟨i,_|_⟩
  · exact ((Joined.lift₁ (Polished.coord _)).mul (.lift₂ (Polished.coord _))).sub
      ((Joined.lift₂ (Polished.coord _)).mul (.lift₁ (Polished.coord _)))
  exact (Joined.lift₁ (Polished.coord _)).sub (.lift₂ (Polished.coord _))

theorem slit_power (r:Raw s t g h w' R) (f:Frame s t g Y₀ J R)
    (u:e'∈t) (o j:Role) (n:Nat):
    Box ((R+R+1)^n) ((slit (Y₀ (name o e')) (Y₀ (name j e')))^n):=by
  have w:Box (R+R+1) (slit (Y₀ (name o e')) (Y₀ (name j e'))):=by
    rw [slit,f.first,f.first]
    have:=r.bx _ (designate r.gr j _ u)
    have:=r.bx _ (designate r.gr o _ u)
    unfold Box at *;grind
  induction n with
  | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];unfold Box;grind
  | succ n a=>rw [Semiring.pow_succ,Semiring.pow_succ];exact a.prod w

theorem raise_pos (u:0<x) (n:Nat):0<x^n:=by
  induction n with
  | zero=>rw [Semiring.pow_zero];grind
  | succ n a=>rw [Semiring.pow_succ];exact OrderedRing.mul_pos a u

def PaleLine (V:Type) (R:K) (J:Nat) (f:(Fin m×Bool→K)→K):Prop:=
  ∀D:Nat,0<D→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K} {L:K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→
      D*count t (fun e=>Box ε (f (bundle (σ e) (τ e))))<s.length^2

theorem bundle_sparse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (h:Polished sk) (u:∃p,sk p≠0):
    PaleLine V R J sk:=by
  obtain ⟨n,_,g⟩:=h
  obtain ⟨F,p,h⟩:=denominator coupled_slit coupled_spoke g
  have v:∃a b,F a b≠0:=by
    obtain ⟨c,e⟩:=u
    refine ⟨entered c 1,entered c 0,?_⟩
    rw [h _ _ c (joined_at c 1 0)]
    have t:slit (entered c 1) (entered c 0)=1:=by simp only [slit,entered,Fin.cases_zero];grind
    rw [t,Semiring.one_pow,Semiring.one_mul]
    exact e
  intro D d
  obtain ⟨N,a,ε,b,f⟩:=joined_sparse law cg bar cp rp jp (show Role.A≠.B by simp) p v D d
  obtain ⟨δ,o,z⟩:=scale_down (raise_pos (show 0<R+R+1 by grind) n) b
  refine ⟨N,a,_,o,?_⟩
  intro s t x y W Y σ τ L e r u g l
  apply Nat.lt_of_le_of_lt _ (f e r u g)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro i hi m
  rw [h _ _ _ (bundle_at g l hi .A .B)]
  have w:=(slit_power r g hi .A .B n).prod m
  rw [show (R+R+1)^n*δ=ε by grind] at w
  exact w

end
end Aperture101.Motion

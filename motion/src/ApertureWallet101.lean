import ApertureLamina101
/- Transport actual slope/intercept rows through an arbitrary finite vector of unbounded scalar lifts. -/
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

def stacked (t:List (Quad V)) (x:V→K) (z:V→Fin q₁→K) (c d:Quad V→Fin q₁→K):Prop:=
  ∀i,Lift t x (fun p=>z p i) (fun e=>c e i) (fun e=>d e i)

def branch (r:Register (Fin m)→K) (a:Bool) :Fin (m+1)→K:=
  Fin.cases (motive:=fun _=>K) (if a then 1 else 0) (fun j=>r (.inl (j,a)))

def cargo (F:Fin q₁→(Fin (m+1)→K)→K) (μ:Fin q₁→K)
    (r:Register (Fin m)→K):Register (Fin q₁)→K:=
  rack3 (layout F (branch r true)) (fun j=>μ j+F j (branch r false))
    (r (.inr none)) (r (.inr (some false))) (r (.inr (some true)))

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tint.branch (b:Bool) (i:Fin (m+1)):
    Tint 1 (fun r:Register (Fin m)→K=>Motion.branch r b i):=by
  cases i using Fin.cases with
  | zero=>simpa only [Motion.branch,Fin.cases_zero] using
      (Tint.lit (n:=1) (ι:=Register (Fin m)) (if b then (1:K) else 0))
  | succ i=>simpa only [Motion.branch,Fin.cases_succ] using
      (Tint.coord (K:=K) (.inl (i,b):Register (Fin m)))

theorem tint_cargo (a:Tint n p₂) (μ:Fin q₁→K) (u:∀j,Linear (w₁ j)):
    Tint n (fun r=>p₂ (cargo w₁ μ r)):=by
  apply a.alter (g:=cargo w₁ μ)
  intro i
  rcases i with ⟨j,_|_⟩|(_|(_|_))
  · exact (Tint.lit _).sum (Tint.linear (g:=fun r=>branch r false) (u j) (Tint.branch false))
  · exact Tint.linear (g:=fun r=>branch r true) (u j) (Tint.branch true)
  · exact Tint.coord (ι:=Register (Fin m)) (.inr none)
  · exact Tint.coord (ι:=Register (Fin m)) (.inr (some false))
  exact Tint.coord (ι:=Register (Fin m)) (.inr (some true))

theorem cargo_rack (a:Y₁ 0=1) (b:Y₂ 0=0) (x y z:K) (μ:Fin q₁→K)
    (F:Fin q₁→(Fin (m+1)→K)→K):
    cargo F μ (rack3 (fun i=>Y₁ i.succ) (fun i=>Y₂ i.succ) x y z)=
    rack3 (layout F Y₁) (fun i=>μ i+F i Y₂) x y z:=by
  let r:=rack3 (fun i:Fin m=>Y₁ i.succ) (fun i=>Y₂ i.succ) x y z
  have l:branch r true=Y₁:=by
    funext i
    cases i using Fin.cases with
    | zero=>exact a.symm
    | succ i=>rfl
  have u:branch r false=Y₂:=by
    funext i
    cases i using Fin.cases with
    | zero=>exact b.symm
    | succ i=>rfl
  unfold cargo
  rw [l,u]
  rfl

theorem cargo_open {x₁:Fin q₁→K} (u:∀j,Linear (w₁ j)) (head:∀i,Y₀ i 0=g i)
    (fit:∀i∈s,∀j,Z₁ i j=μ₁ j+w₁ j (Y₀ i))
    (p:affineRows g s Z₁ 1 0 ell₁) (q:affineRows g s Z₁ 0 1 x₁)
    (x y z:K):
    ∃v,cargo w₁ μ₁ v=rack3 ell₁ x₁ x y z:=by
  obtain ⟨a,h,h₁⟩:=realize_row u head fit p
  obtain ⟨b,j,j₁⟩:=realize_row u head fit q
  have t:layout w₁ a=ell₁:=by
    funext i;have:=h₁ i;unfold layout;grind
  have w:(fun i=>μ₁ i+w₁ i b)=x₁:=by
    funext i;have:=j₁ i;grind
  refine ⟨_,(cargo_rack h j x y z μ₁ w₁).trans ?_⟩
  rw [t,w]
end algebra

theorem dual_single (r:Raw s t g h w' R) (u:e'∈t)
    (picked:∀o:Role,a*g (name o e')+b=c*g (name o e')+d):a=c ∧ b=d:=by
  have i:g e'.a+1≤g e'.b:=(r.gp _ u _ u).1
  have v:a*g e'.a+b=c*g e'.a+d:=picked .A
  have z:a*g e'.b+b=c*g e'.b+d:=picked .B
  have p:(a-c)*(g e'.a-g e'.b)=0:=by grind
  have:a-c=0:=by grind
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stacked.represent (f:Frame s t g Y₀ J R) (v:stacked t g Z₁ C₂ D₂):
    ∃μ:Fin q₁→K,∃F:Fin q₁→(Fin (m+1)→K)→K,
      (∀j,Linear (F j)) ∧ ∀i∈s,∀j,Z₁ i j=μ j+F j (Y₀ i):=by
  have a (j:Fin q₁):∃b F,Linear F ∧ ∀i∈s,Z₁ i j=b+F (Y₀ i):=
    f.spans (fun i=>Z₁ i j) ⟨_,_,v j⟩
  exact ⟨fun j=>(a j).choose,fun j=>(a j).choose_spec.choose,
    fun j=>(a j).choose_spec.choose_spec.1,
    fun i b j=>(a j).choose_spec.choose_spec.2 i b⟩

theorem stacked.cargo_at (r:Raw s t g h w' R) (f:Frame s t g Y₀ J R)
    (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L) (z:stacked t g Z₁ C₂ D₂)
    (u:∀j,Linear (w₁ j)) (fit:∀i∈s,∀j,Z₁ i j=μ₁ j+w₁ j (Y₀ i)) (p:e'∈t) (k:Nat):
    cargo w₁ μ₁ (audit k g (depose σ₀) (depose τ₀) e')=audit k g C₂ D₂ e':=by
  have a:σ₀ e' 0=1 ∧ τ₀ e' 0=0:=by
    apply dual_single r p
    intro o
    have t:=l.lines 0 (List.mem_finRange _) _ p o
    simp only [f.first] at t
    grind
  have h₁ (i:Fin q₁):w₁ i (σ₀ e')=C₂ e' i ∧ μ₁ i+w₁ i (τ₀ e')=D₂ e' i:=by
    apply dual_single r p
    intro o
    exact ((lit_from l (u i) (μ₁ i)) e' p o).symm.trans
      ((fit _ (designate r.gr o _ p) i).symm.trans (z i _ p o))
  have t:layout w₁ (σ₀ e')=C₂ e':=by funext i;exact (h₁ i).1
  have w:(fun j=>μ₁ j+w₁ j (τ₀ e'))=D₂ e':=by funext i;exact (h₁ i).2
  unfold audit depose
  rw [cargo_rack a.1 a.2,t,w]

/-- Any bounded-degree identity on sufficiently many rows extends to the full affine envelopes
of slopes, intercepts and all three angular coordinates, independently. -/
theorem blanket (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k n:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→Strong s t J→
      ∀{q:Nat} {Z:V→Fin q→K} {C E:Quad V→Fin q→K} {P:(Register (Fin q)→K)→K},
      stacked t x Z C E→Tint n P→s.length^2≤D*count t (fun e=>P (audit k x C E e)=0)→
      ∀u v:Fin q→K,affineRows x s Z 1 0 u→affineRows x s Z 0 1 v→
      ∀a b c:K,P (rack3 u v a b c)=0:=by
  obtain ⟨N,p,f⟩:=regular_frame law cg bar cp rp jp dp k n
  refine ⟨N,p,?_⟩
  intro s t x y W l r j q Z C E P v h d u w hu hw a b c
  obtain ⟨m,_,Y,σ,τ,fr,o,yy⟩:=f l r j
  obtain ⟨μ,G,t₀,k₀⟩:=v.represent fr
  obtain ⟨b',e⟩:=cargo_open t₀ fr.first k₀ hu hw a b c
  rw [←e]
  apply yy.defines (tint_cargo h μ t₀)
  refine Nat.le_trans d (Nat.mul_le_mul_left _ ?_)
  apply count_mono
  intro e he eq
  rw [v.cargo_at r fr o t₀ k₀ he k]
  exact eq

theorem verified_rows (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D) (k n:Nat):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→Strong s t J→
      ∀{q:Nat} {Z:V→Fin q→K} {C E:Quad V→Fin q→K},
      stacked t x Z C E→firmRows x s Z→regularSet n k D s t x C E:=by
  obtain ⟨N,p,f⟩:=blanket law cg bar cp rp jp dp k n
  refine ⟨N,p,?_⟩
  intro s t x y W l r j q Z C E v h P a u
  apply Nat.lt_of_not_ge
  intro paid
  obtain ⟨b,w⟩:=u
  apply w
  have z:b=rack3 (fun i=>b (.inl (i,true))) (fun i=>b (.inl (i,false)))
      (b (.inr none)) (b (.inr (some false))) (b (.inr (some true))):=by
    funext i
    rcases i with ⟨j,_|_⟩|(_|(_|_)) <;> rfl
  exact (congrArg P z).trans (f l r j v a paid _ _ h.all h.all _ _ _)

end
end Aperture101.Motion

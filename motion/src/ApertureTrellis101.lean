import ApertureMeteor101
/- A freely ordered triple does not annihilate any nonzero trivariate Horner array. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

abbrev Trio := Nat × Nat × Nat
abbrev Index3 := Role × Trio
def cube (k:Nat) : List Trio :=
  (List.range k).flatMap fun i=>(List.range k).flatMap fun j=>(List.range k).map fun l=>(i,j,l)

theorem in_cube {i:Trio}:i∈cube k↔ i.1<k ∧ i.2.1<k ∧ i.2.2<k:=by
  rcases i with ⟨a,b,c⟩;simp [cube];grind

def sectors (k:Nat) : List Index3:=
  roster.flatMap fun p=>(cube k).map fun i=>(p,i)

theorem in_sector {i:Index3}:i∈sectors k↔ i.2∈cube k:=by
  rcases i with ⟨p,t⟩;simp [sectors,all_names]

def prism (k:Nat) (u:Trio→K) (x y z:K):=
  stripe k (fun i=>stripe k (fun j=>stripe k (fun l=>u (i,j,l)) x) y) z

def surface (k:Nat) (M:Index3→K) (θ:Role→K) (p:Role):=
  prism k (fun i=>M (p,i)) (θ (go p)) (θ (go (go p))) (θ (go (go (go p))))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_from (h:∀i<k,S (u₀ i)) (b:Base S) : Unary S (stripe k u₀):=by
  induction k generalizing u₀ with
  | zero=>exact .const b.zero
  | succ k ih=>
    change Unary S (fun z=>u₀ 0+stripe k (fun i=>u₀ (i+1)) z*z)
    rw [show (fun z=>u₀ 0+stripe k (fun i=>u₀ (i+1)) z*z)=
      (fun z=>u₀ 0-(0-stripe k (fun i=>u₀ (i+1)) z*z)) by funext;grind]
    exact (unary b).sub (Unary.const (h _ (by omega))) ((unary b).sub (Unary.const b.zero)
      ((unary b).mul (ih (u₀:=fun i=>u₀ (i+1)) (fun i j=>h _ (by omega))) (Unary.variableZ b)))

theorem stripe_nz (h:∀i<k,S (u₀ i)) (b:Base S) (w:¬Dep S p)
    (q:stripe k u₀ p=0) : ∀i<k,u₀ i=0:=by
  intro j t
  apply Classical.byContradiction
  intro no
  obtain ⟨l,_,d⟩:=few_roots (u₀:=u₀) ⟨j,t,no⟩
  have upper (a:List K):∃x,∀y∈a,y<x:=by
    induction a with
    | nil=>exact ⟨0,by simp⟩
    | cons i a ih=>
      obtain ⟨x,h⟩:=ih
      by_cases b:i<x
      · exact ⟨x,fun y r=>by rcases List.mem_cons.mp r with rfl|v;exact b;exact h _ v⟩
      exact ⟨i+1,fun y r=>by
        rcases List.mem_cons.mp r with rfl|v
        · grind
        have:=h _ v;grind⟩
  obtain ⟨x,h₀⟩:=upper l
  have:=h₀ x (d x ((stripe_from h b).rigid b w q x))
  grind

theorem prism_rigid {u:Trio→K} {a b c:K}
    (s:Base S) (g:Free S [a,b,c]) (h:∀i∈cube k,S (u i)) (z:prism k u a b c=0) :
    ∀i∈cube k,u i=0:=by
  cases g with
  | cons aa o=>
    cases o with
    | cons bb p=>
      cases p with
      | cons cc _=>
        have h₀ (i j:Nat) (i₀:i<k) (j₀:j<k) :
            ∀l<k,S (u (i,j,l)):=fun l l₀=>h _ (in_cube.mpr ⟨i₀,j₀,l₀⟩)
        have h₁ (i:Nat) (i₀:i<k) :
            ∀j<k,Gen S [a] (stripe k (fun l=>u (i,j,l)) a):=
          fun j j₀=>(stripe_from (u₀:=fun l=>u (i,j,l)) (h₀ i j i₀ j₀) s).value a
        have h₂ (i:Nat) (i₀:i<k) :
            Gen (Gen S [a]) [b] (stripe k (fun j=>stripe k (fun l=>u (i,j,l)) a) b):=
          (stripe_from (u₀:=fun j=>stripe k (fun l=>u (i,j,l)) a) (h₁ i i₀) (Gen.base _ _)).value b
        intro r r₀
        rcases r with ⟨i,j,l⟩
        obtain ⟨i₀,j₀,l₀⟩:=in_cube.mp r₀
        have c₀:=stripe_nz (u₀:=fun i=>stripe k (fun j=>stripe k (fun l=>u (i,j,l)) a) b)
          h₂ (Gen.base _ _) cc z i i₀
        have b₀:=stripe_nz (u₀:=fun j=>stripe k (fun l=>u (i,j,l)) a)
          (h₁ _ i₀) (Gen.base _ _) bb c₀ j j₀
        exact stripe_nz (u₀:=fun l=>u (i,j,l)) (h₀ i j i₀ j₀) s aa b₀ _ l₀

variable {M₀:Index3→K}
def Manifest (k:Nat) (M:Index3→K):=
  (∀i∈sectors k,Box (1:K) (M i)) ∧ ∀p:Role,∃i∈cube k,M (p,i)=1

theorem sky_no (s:Base S) (d:Constellation S θ) (g:∀i∈sectors k,S (M₀ i))
    (m:Manifest k M₀) (z:∀p:Role,surface k M₀ θ p=0):False:=by
  obtain ⟨p,d⟩:=d
  have f:Free S [θ (go p),θ (go (go p)),θ (go (go (go p)))] := by
    apply d <;> cases p <;> simp [go]
  obtain ⟨i,h,e⟩:=m.2 p
  have:=prism_rigid (u:=fun l=>M₀ (p,l)) s f (fun _ t=>g _ (in_sector.mpr t)) (z p) _ h
  grind

theorem surface_limit {Y:Nat→Index3→K}
    (u:∀i∈sectors k,Follows A (fun n=>Y n i) (M₀ i))
    (v:∀p,Follows A (fun n=>α n p) (θ p)) (p:Role):
    Follows A (fun n=>surface k (Y n) (α n) p) (surface k M₀ θ p):=by
  unfold surface prism
  refine stripe_limit ?_ (v _)
  intro i a
  refine stripe_limit ?_ (v _)
  intro j b
  refine stripe_limit ?_ (v _)
  intro l c
  exact u (p,i,j,l) (in_sector.mpr (in_cube.mpr ⟨a,b,c⟩))

end
end Aperture101.Glint

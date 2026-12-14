import ApertureSap101
/- Localized normalization of one polynomial per omitted role. -/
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

variable {M₀:Index3→K} {C₀:Nat→Index3→K}

variable {M' : Index3→Quad V→K}

variable {p':Role} {r₀:Trio} {σ:Role→Trio}

def Trophy (k:Nat) (u:Trio→K) (j:Trio) :=
  j∈cube k ∧ u j≠0 ∧ ∀i∈cube k,magnitude (u i)≤magnitude (u j)

theorem trophy {u:Trio→K} (h:∃i∈cube k,u i≠0) : ∃j,Trophy k u j:=by
  suffices uniform:∀l:List Trio,(∃i∈l,u i≠0)→
      ∃j∈l,u j≠0 ∧ ∀i∈l,magnitude (u i)≤magnitude (u j) from uniform _ h
  intro l
  induction l with
  | nil=>simp
  | cons i l ih=>
    intro e
    by_cases b:∃j∈l,u j≠0
    · obtain ⟨j,m,q,p⟩:=ih b
      by_cases d:magnitude (u i)≤magnitude (u j)
      · refine ⟨j,List.mem_cons_of_mem _ m,q,?_⟩
        intro r s
        rcases List.mem_cons.mp s with rfl|s
        · exact d
        exact p _ s
      have n:u i≠0:=by unfold magnitude at d;split at d <;> split at d <;> grind
      refine ⟨i,List.mem_cons_self ..,n,?_⟩
      intro r s
      rcases List.mem_cons.mp s with rfl|s
      · exact Std.le_refl _
      exact Std.le_trans (p _ s) (by grind)
    have q:∀j∈l,u j=0:=fun j a=>Classical.byContradiction fun r=>b ⟨j,a,r⟩
    have n:u i≠0:=by
      obtain ⟨j,m,h⟩:=e
      rcases List.mem_cons.mp m with rfl|s
      · exact h
      exact (h (q _ s)).elim
    refine ⟨i,List.mem_cons_self ..,n,?_⟩
    intro r s
    rcases List.mem_cons.mp s with rfl|s
    · exact Std.le_refl _
    rw [q _ s];unfold magnitude;split <;> grind

def paintings (k:Nat) : List (Role→Trio):=
  (cube k).flatMap fun a=>(cube k).flatMap fun b=>(cube k).flatMap fun c=>
    (cube k).map fun d p=>match p with
    | .A=>a
    | .B=>b
    | .C=>c
    | .D=>d

theorem paint (h:∀p:Role,σ p∈cube k):σ∈paintings k:=by
  refine List.mem_flatMap.mpr ⟨_,h .A,List.mem_flatMap.mpr ⟨_,h .B,List.mem_flatMap.mpr
    ⟨_,h .C,List.mem_map.mpr ⟨_,h .D,?_⟩⟩⟩⟩
  funext p;cases p <;> rfl

def Winners (k:Nat) (M:Index3→K) (σ:Role→Trio):=
  ∀p:Role,Trophy k (fun i=>M (p,i)) (σ p)

def fraction3 (M:Index3→K) (σ:Role→Trio) (i:Index3):=M i/M (i.1,σ i.1)

def shell_near (k:Nat) (δ:K) (M:Index3→K) (θ:Role→K):=
  ∀p:Role,∃i∈cube k,M (p,i)≠0 ∧ Box (δ*magnitude (M (p,i))) (surface k M θ p)

theorem chosen (h:shell_near k δ M₀ θ):∃σ∈paintings k,Winners k M₀ σ:=by
  have r(p:Role):∃i,Trophy k (fun i=>M₀ (p,i)) i:=by
    obtain ⟨i,m,n,_⟩:=h p
    exact trophy ⟨i,m,n⟩
  obtain ⟨σ,t⟩:=Classical.axiomOfChoice r
  exact ⟨σ,paint (fun p=>(t p).1),t⟩

theorem winner_bounds (h:Winners k M₀ σ):Manifest k (fraction3 M₀ σ):=by
  constructor
  · intro i o
    refine magnify (h i.1).2.1 ?_
    have v: magnitude (M₀ i) ≤ magnitude (M₀ (i.1,σ i.1)):=(h i.1).2.2 _ (in_sector.mp o)
    unfold magnitude at v ⊢
    unfold Box
    split at v <;> grind
  intro p
  exact ⟨_,(h p).1,by unfold fraction3;rw [Field.div_eq_mul_inv];exact Field.mul_inv_cancel (h p).2.1⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem fraction3_surface (k:Nat) (M:Index3→K) (σ:Role→Trio) (θ:Role→K) (p:Role):
    surface k (fraction3 M σ) θ p=surface k M θ p/M (p,σ p):=by
  let r:=(M (p,σ p))⁻¹
  have e: (fun i=>fraction3 M σ (p,i))=(fun i=>r*M (p,i)):=by
    funext;unfold fraction3 r;rw [Field.div_eq_mul_inv];grind
  unfold surface
  rw [e]
  simp only [prism,stripe_scale,Field.div_eq_mul_inv,r]
  grind

theorem winner_close (h:Winners k M₀ σ) (a:shell_near k δ M₀ θ) (j:0<δ):
    ∀p:Role,Box δ (surface k (fraction3 M₀ σ) θ p):=by
  intro p
  rw [fraction3_surface]
  obtain ⟨i,m,_,z⟩:=a p
  exact magnify (h p).2.1 (z.widen (OrderedRing.mul_le_mul_of_nonneg_left
    ((h p).2.2 i m) (Std.le_of_lt j)))

end
end Aperture101.Glint

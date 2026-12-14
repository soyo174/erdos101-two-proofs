import ApertureResin101
/- Choose the omitted angle once and for all, before all accuracy and degree parameters. -/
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

variable {G₃:Index3→K→K→K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_pad (hk:k≤n) (f:∀i<k,v₀ i=u₀ i) (g:∀i,k≤i→i<n→v₀ i=0) (z:K) :
    stripe n v₀ z=stripe k u₀ z:=by
  induction k generalizing n u₀ v₀ with
  | zero=>exact stripe_zero (fun i u=>g _ (by omega) u) z
  | succ k ih=>
    cases n with
    | zero=>omega
    | succ n=>
      rw [stripe,stripe,f _ (by omega),ih (n:=n) (u₀:=fun r=>u₀ (r+1)) (v₀:=fun r=>v₀ (r+1))
          (by omega) (fun _ u=>f _ (by omega)) (fun _ u v=>g _ (by omega) (by omega))]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prism_pad {U₀ V₀:Trio→K} (hk:k≤n) (f:∀i∈cube k,V₀ i=U₀ i)
    (g:∀i,i∉cube k→V₀ i=0) (a b c:K) : prism n V₀ a b c=prism k U₀ a b c:=by
  unfold prism
  apply stripe_pad hk
  · intro i t
    apply stripe_pad hk
    · intro j u
      exact stripe_pad hk (fun _ v=>f _ (in_cube.mpr ⟨t,u,v⟩))
        (fun _ v _=>g _ (fun h=>Nat.not_lt_of_ge v (in_cube.mp h).2.2)) a
    intro j u _
    exact stripe_zero (fun _ _=>g _ (fun h=>Nat.not_lt_of_ge u (in_cube.mp h).2.1)) a
  intro i t _
  exact stripe_zero (fun _ _=> stripe_zero
    (fun _ _=>g _ (fun h=>Nat.not_lt_of_ge t (in_cube.mp h).1)) a) b

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ScreenPoly.more (u:ScreenPoly K d P₂) (h:d≤n):ScreenPoly K n P₂:=by
  induction u with
  | zero=>exact .zero
  | mono a i j b=>exact .mono _ _ _ (by omega)
  | sub _ _ a b=>exact .sub a b

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem evasion.smaller (h:evasion x w t p' n n n δ)
    (a:k≤n) (b:d≤n) (c:Q≤n):evasion x w t p' k d Q δ:=by
  intro G p
  let M:=fun (i:Trio)=>if i∈cube k then G i else fun _ _=>0
  have l(i:Trio)(u:i∈cube k):i∈cube n:=by
    rw [in_cube] at *;omega
  have gen:living n n M:=by
    constructor
    · intro j _
      unfold M;split
      · next u=>exact (p.1 j u).more b
      exact .zero
    obtain ⟨j,m,hj⟩:=p.2
    exact ⟨j,l j m,by simp only [M,if_pos m];exact hj⟩
  apply Nat.lt_of_le_of_lt _ (h M gen)
  apply Nat.mul_le_mul c
  apply count_mono
  rintro e _ ⟨j,t,h₀⟩
  refine ⟨j,l j t,?_⟩
  rw [prism_pad (U₀:=fun i=>G i (w e).1 (w e).2) a
    (fun _ t=>by simp only [M,if_pos t]) (fun _ t=>by simp only [M,if_neg t])]
  simp only [M,if_pos t]
  exact h₀

theorem nectar (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H):
    ∃J:Nat,0<J ∧ ∃p:Role,∀Q k d:Nat,∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free (B:K) H J I t x y w X Y W ∧ evasion x w t p k d Q δ:=by
  obtain ⟨J,j,h⟩:=retort law cg bar cp b g
  let F:Nat→Role→Prop:=fun n p=>∃δ:K,0<δ ∧
      ∀I N:Nat,∃t:List (Quad V),∃ x y w X Y W,
        N<t.length ∧ Spray free (B:K) H J I t x y w X Y W ∧
          evasion x w t p (n+1) (n+1) (n+1) δ
  have f(n:Nat):∃p∈roster,F n p:=by
    obtain ⟨δ,hδ,p,l⟩:=h (n+1) (n+1) (n+1) (by omega)
    exact ⟨p,all_names p,δ,hδ,l⟩
  obtain ⟨p,_,z⟩:=free.some roster F (free.all f)
  refine ⟨J,j,p,?_⟩
  intro Q k d
  obtain ⟨n,r,⟨δ,dp,a⟩⟩:=Ultra.exists_at (free.both
    (free.tails (P:=fun n=>Q+k+d≤n) ⟨Q+k+d,fun _ v=>v⟩) z)
  refine ⟨δ,dp,?_⟩
  intro I N
  obtain ⟨t,x,y,w,X,Y,W,o,s,g⟩:=a I N
  exact ⟨_,_,_,_,_,_,_,o,s,g.smaller (by omega) (by omega) (by omega)⟩

end
end Aperture101.Glint

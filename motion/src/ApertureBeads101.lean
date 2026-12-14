import ApertureHarps101
/- Compactify chart-dependent coefficient menus of bounded degree; the resulting absolute threshold is uniform. -/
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

theorem ink_freeze {F:Nat→ChartCoef K} (cp:Supremum K)
    (a:∀i∈ilist n ℓ.length,Follows free (fun u=>F u i) (f₄ i)) (lp:0≤L) (p:0<ε):
    free.p (fun j=>∀v:ι→K,(∀i,Box L (v i))→
      Box (tiny K j) (ink n ℓ (F j) v)→Box ε (ink n ℓ f₄ v)):=by
  let U (j:Nat) (v:ι→K):=(∀i,Box L (v i)) ∧
    Box (tiny K j) (ink n ℓ (F j) v) ∧ ¬Box ε (ink n ℓ f₄ v)
  have avail (n:Nat):∃v:ι→K,(∀i,Box L (v i)) ∧ ((∃w,U n w)→U n v):=by
    by_cases h:∃v,U n v
    · obtain ⟨v,h⟩:=h
      exact ⟨_,h.1,fun _=>h⟩
    exact ⟨fun _=>0,fun _=>by unfold Box;grind,fun w=>(h w).elim⟩
  let v n:=(avail n).choose
  obtain ⟨b,f⟩:=follows_pack (P₂:=v) cp (fun n=>(avail n).choose_spec.1)
  have h:=ink_limit a f
  have k:=ink_limit (ℓ:=ℓ) (n:=n) (F:=fun _=>f₄) (f₄:=f₄)
    (fun i _=>Follows.fixed free (f₄ i)) f
  obtain ⟨d,dp,u⟩:=scale_down (w:=(3:K)) (by grind) p
  apply free.more (free.both (h d dp) (free.both (k d dp) (tiny_follows cp d dp)))
  intro n m w e b
  apply Classical.byContradiction
  intro t
  have z:U n (v n):=(avail n).choose_spec.2 ⟨w,e,b,t⟩
  unfold U Box at *
  grind

theorem face_bounds (k:Nat) (r:Raw s t g h w' R)
    (l:ArrayLift t g (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (rp:0≤R) (lp:0≤L) (p:e'∈t) (i:Fin m×Bool⊕Role):
    Box (R+L) (face k g σ₀ τ₀ e' i):=by
  rcases i with ⟨i,b⟩|o
  · have:=l.sizes i.succ (List.mem_finRange _) _ p
    change Box (R+L) (bundle (σ₀ e') (τ₀ e') (i,b))
    unfold bundle;split <;> unfold Box at * <;> grind
  exact (r.bx _ (designate r.gr (spinRole k o) _ p)).widen (by grind)

theorem moving (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (k n:Nat) (lp:0≤L) (h:ℓ₀.Nodup) (a:0<D):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→∀f:ChartCoef K,
      presented (ilist n (ℓ₀.length+3)) f→
      D*count t (fun e=>Box ε (ink n (fingers ℓ₀) f (face k x σ τ e)))<s.length^2:=by
  apply Classical.byContradiction
  intro no
  let miss (l:Nat) (f:ChartCoef K):=
    presented (ilist n (ℓ₀.length+3)) f ∧
    ∃(s:List V) (t:List (Quad V)) (x y:V→K) (W:Quad V→K×K) (Y:V→Fin (m+1)→K)
        (σ τ:Quad V→Fin (m+1)→K),
    l+1≤s.length ∧ Raw s t x y W R ∧ Strong s t J ∧ Frame s t x Y J R ∧
      ArrayLift t x (List.finRange (m+1)) Y σ τ L ∧
      s.length^2≤D*count t (fun e=>Box (tiny K l) (ink n (fingers ℓ₀) f (face k x σ τ e)))
  have each (l:Nat):∃f,miss l f:=by
    apply Classical.byContradiction
    intro empty
    apply no
    refine ⟨l+1,by omega,_,tiny_pos K l,?_⟩
    intro s t x y W Y σ τ a b c d e f u
    exact Nat.lt_of_not_ge fun j=>empty ⟨_,u,s,t,x,y,W,Y,σ,τ,a,b,c,d,e,j⟩
  let F l:=(each l).choose
  obtain ⟨f,u,lim⟩:=polish_limit cp (F:=F) (free.all fun l=>(each l).choose_spec.1)
  obtain ⟨N,_,ε,p,e⟩:=canvas_ink law cg bar cp rp jp k L h u a
  have m₁:(fingers ℓ₀).length=ℓ₀.length+3:=by simp [fingers]
  rw [←m₁] at lim
  obtain ⟨l,w,z⟩:=Ultra.exists_at (free.both (free.tails (P:=fun n=>N≤n) ⟨N,fun _ t=>t⟩)
    (ink_freeze cp (ℓ:=fingers ℓ₀) (F:=F) lim (show 0≤R+L by grind) p))
  obtain ⟨s,t,x,y,W,Y,σ,τ,b,r,g,o,q,v⟩:=(each l).choose_spec.2
  refine Nat.not_lt_of_ge (Nat.le_trans v (Nat.mul_le_mul_left _ ?_))
    (e (by omega) r g o q)
  apply count_mono
  exact fun e i=>z _ (face_bounds k r q rp lp i)

theorem moving_exact (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (k n:Nat) (lp:0≤L) (h:ℓ₀.Nodup) (a:0<D):
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {Y:V→Fin (m+1)→K}
        {σ τ:Quad V→Fin (m+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Frame s t x Y J R→
      ArrayLift t x (List.finRange (m+1)) Y σ τ L→∀f:ChartCoef K,
      (∃i∈ilist n (ℓ₀.length+3),f i≠0)→
      D*count t (fun e=>ink n (fingers ℓ₀) f (face k x σ τ e)=0)<s.length^2:=by
  obtain ⟨N,w,ε,p,e⟩:=moving law cg bar cp rp jp k n lp h a
  refine ⟨_,w,?_⟩
  intro s t x y W Y σ τ b r g o q f u
  obtain ⟨c,j⟩:=polish u
  apply Nat.lt_of_le_of_lt _ (e b r g o q _ j)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e _ a
  unfold ink at *
  rw [script_scale,a]
  unfold Box;grind

end
end Aperture101.Motion

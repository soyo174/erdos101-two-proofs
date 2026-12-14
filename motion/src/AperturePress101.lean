import ApertureGridiron101
/- Three separated samples resolve the quadratic term; transfer the resulting oscillation bound over a large neighborhood. The selector argument is adapted from Array101.Reed.focus. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

open Array101.Reed (plus diff linked)
variable {C B₀ E₀ A₀:K} {L₁ L₂ L₃:List K} {z₁ z₂ z₃:V→K}
  {Z:V→Fin (q₀+1+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1+1)→K}

open Array101
open CapVal101 (attends)
open Array101.Hol (select_in count_total total_plus total_mono yes)
open Array101.Wave (singlemem link)
open Array101.Abel (selected)


theorem fan (q:Raw s t X Y W R) (g:Strong s t J) (ns:2≤s.length)
    (ok P:V→Prop)
    (few:4*J*count s (fun i=>¬ok i)<s.length)
    (p:V) (sp:p∈s) (op:ok p)
    (each:∀e∈t,(∀j:Role,ok (name j e))→∀i:Role,name i e=p→∀k:Role,P (name k e)):
    s.length≤4*J*count s P:=by
  let E:=Hol.select t (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem q.gr.nv sp,Nat.one_mul] at a
  rw [singlemem q.gr.nv sp] at j
  have b:s.length≤2*J*E.length:=by
    rw [Nat.mul_assoc];unfold E;change _≤2*(J*count _ _);omega
  let bad:=fun i=>¬ok i
  let H:=Hol.select s (fun i=>bad i ∨ P i)
  have pair (e:Quad V) : ∃r:V,e∈E→r∈H ∧ attends e r ∧ r≠p:=by
    by_cases u:e∈E
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      have nb (k:Role) (n:k≠i):name k e≠p:=eq ▸ role_distinct (q.gr.g.properE _ he) n
      by_cases B:∃k:Role,k≠i ∧ bad (name k e)
      · obtain ⟨k,n,ak⟩:=B
        exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inl ak⟩,Meridian.chosen k e,nb k n⟩⟩
      obtain ⟨k,_,_,n,_⟩:=Wave.other i
      have ck:P (name k e):=each e he (fun o=>by
        by_cases n:o=i
        · rw [n,eq];exact op
        exact Classical.byContradiction (fun h=>B ⟨o,n,h⟩)) i eq k
      exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inr ck⟩,Meridian.chosen k e,nb k n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈E): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈E):= (pair e).choose_spec he
  have n:E.length≤H.length:=by
    refine Abel.charge (m:=H) (f:=f) (q.gr.nd.sublist List.filter_sublist)
      (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels q.gr q.sh q.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2
  have l:H.length≤count s bad + count s P:=by
    change count s (fun i=>bad i ∨ P i)≤_
    rw [count_total,count_total,count_total,←total_plus]
    apply total_mono;intro i _;unfold yes;grind
  have r:=Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans n l))
  change 4*J*count s bad<s.length at few
  change s.length≤4*J*count s P
  rw [Nat.mul_add] at r
  simp only [Nat.mul_assoc] at few r ⊢
  omega


theorem first_diff (x y a b c d:K) (v:1≤rad (x-y))
    (k:rad (a*x+d+x*(b*x+c))≤E₀) (l:rad (a*y+d+y*(b*y+c))≤E₀):
    rad (a+c+b*(x+y))≤2*E₀:=by
  have h:=diff k l
  rw [show a*x+d+x*(b*x+c)-(a*y+d+y*(b*y+c))=(x-y)*(a+c+b*(x+y)) by grind,mag_mul] at h
  have:=OrderedRing.mul_le_mul_of_nonneg_right v (mag_nonneg (a+c+b*(x+y)))
  grind

theorem second_diff (x y z a b c d:K) (v:1≤rad (x-y)) (u:1≤rad (x-z)) (w:1≤rad (y-z))
    (k:rad (a*x+d+x*(b*x+c))≤E₀) (l:rad (a*y+d+y*(b*y+c))≤E₀)
    (j:rad (a*z+d+z*(b*z+c))≤E₀):
    rad b≤4*E₀:=by
  have h:=diff (first_diff x y a b c d v k l) (first_diff x z a b c d u k j)
  rw [show a+c+b*(x+y)-(a+c+b*(x+z))=(y-z)*b by grind,mag_mul] at h
  have:=OrderedRing.mul_le_mul_of_nonneg_right w (mag_nonneg b)
  grind

def shrink (R δ η:K):K:=δ+δ+8*R*(η+(δ+R*δ))

theorem narrow_slope (q:Raw s t X Y W R)
    {Z₁ Z₂:Quad V→K×K} (a:Soft t X z₁ Z₁ δ) (b:Soft t X z₂ Z₂ δ)
    (m:e₁∈t) (lim:∀j:Role,rad (z₁ (name j e₁)+X (name j e₁)*z₂ (name j e₁))≤η)
    (i j:Role):rad (z₂ (name i e₁)-z₂ (name j e₁))≤shrink R δ η:=by
  let f:=fun k=>X (name k e₁)
  let v:=Z₁ e₁
  let w:=Z₂ e₁
  have p (k:Role):rad (v.1*f k+v.2+f k*(w.1*f k+w.2))≤η+(δ+R*δ):=by
    have x:rad (f k)≤R:=(rad_box ..).mpr (q.bx _ (Meadow.seen q m k))
    have c:=diff (lim k) (plus ((rad_box ..).mpr (a _ m k)) (product x ((rad_box ..).mpr (b _ m k))))
    apply Std.le_trans _ c
    apply Std.le_of_eq
    apply congrArg rad
    unfold f v w
    grind
  have c:=second_diff (f .A) (f .B) (f .C) v.1 w.1 w.2 v.2
    (Wave.rad_delta q.gp (by simp:Role.A≠.B) m)
    (Wave.rad_delta q.gp (by simp:Role.A≠.C) m)
    (Wave.rad_delta q.gp (by simp:Role.B≠.C) m) (p .A) (p .B) (p .C)
  have l:=diff ((rad_box ..).mpr (q.bx _ (Meadow.seen q m i)))
    ((rad_box ..).mpr (q.bx _ (Meadow.seen q m j)))
  have d:=plus (diff ((rad_box ..).mpr (b _ m i)) ((rad_box ..).mpr (b _ m j))) (product c l)
  apply Std.le_trans _ (Std.le_trans d (by unfold shrink;grind))
  apply Std.le_of_eq
  apply congrArg rad
  unfold w
  grind

end Slurry
end Ridge
end
end Aperture101.Motion

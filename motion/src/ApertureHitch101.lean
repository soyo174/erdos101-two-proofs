import ApertureVane101
import ApertureCleat101
/- A finite detector obstruction for bad angular subspaces, retaining the full vertical kernel. -/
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

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}


open Slurry (load collapse)
variable {F₁:List (Mode V K)} {l₀:Sheet V K}

def blend (l:List (Mode V K)) (w:List K):Mode V K:=
  ⟨fun i=>Slurry.mix w (l.map (fun r=>r.u i)),fun i=>Slurry.mix w (l.map (fun r=>r.v i))⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem blended (v:∀r∈F₁,Fits t X W r) (w:List K):Fits t X W (blend F₁ w):=by
  have z:Fits t X W ⟨fun _=>0,fun _=>0⟩:=by
    refine ⟨fun _=>(0,0),?_⟩
    intro e h i;dsimp;grind
  induction F₁ generalizing w with
  | nil=>
    cases w <;> simpa [blend,Slurry.mix] using z
  | cons h l ih=>
    cases w with
    | nil=>simpa [blend,Slurry.mix] using z
    | cons b w=>
      have i:=ih (fun i m=>v i (List.mem_cons_of_mem _ m)) w
      have j:blend (h::l) (b::w)= reset (blend l w) h (-b):=by
        simp only [blend,reset,List.map_cons,Slurry.mix]
        congr <;> funext p <;> grind
      rw [j]
      exact (fits_linear t X W).reset_ok i (v h (by simp)) _

theorem summit (s:List V) (r:Mode V K):
    Quiet s r ∨ ∃p∈s,0<rad (r.u p) ∧ Small s r (rad (r.u p)):=by
  induction s with
  | nil=>exact Or.inl (by simp [Quiet])
  | cons p s ih=>
    have q:0≤rad (r.u p):=mag_nonneg _
    rcases ih with b|⟨i,m,l,k⟩
    · by_cases y:r.u p=0
      · exact Or.inl (by intro i m;rcases List.mem_cons.mp m with rfl|v;exact y;exact b i v)
      refine Or.inr ⟨p,by simp,by unfold rad;split <;>grind,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|v
      · exact Std.le_refl _
      rw [b i v];unfold rad;split <;>grind
    by_cases f:rad (r.u p)≤rad (r.u i)
    · refine Or.inr ⟨i,List.mem_cons_of_mem _ m,l,?_⟩
      intro j h;rcases List.mem_cons.mp h with rfl|v;exact f;exact k _ v
    refine Or.inr ⟨p,by simp,by grind,?_⟩
    intro j h;rcases List.mem_cons.mp h with rfl|v
    · exact Std.le_refl _
    have:=k _ v;grind

def Peak (s:List V) (r:Mode V K):Prop:=
  Small s r 1 ∧ ∃i∈s,rad (r.u i)=1

theorem scale_peak (h:¬Quiet s r):∃c:K,Peak s (scale r c):=by
  obtain ⟨p,m,f,g⟩:=(summit s r).resolve_left h
  let w:=rad (r.u p)
  have e:=Field.inv_mul_cancel (by grind:w≠0)
  have q:0<w⁻¹:=by
    apply Classical.byContradiction;intro b
    have v:=OrderedRing.mul_nonneg (by grind:0≤ -w⁻¹) (by grind:0≤w)
    grind
  have z:rad w⁻¹=w⁻¹:=by unfold rad;split <;>grind
  refine ⟨w⁻¹,?_,p,m,?_⟩
  · intro i j
    change rad (w⁻¹*r.u i)≤1
    rw [mag_mul,z]
    have u:=OrderedRing.mul_nonneg (Std.le_of_lt q) (show 0≤w-rad (r.u i) by have:=g _ j;grind)
    grind
  change rad (w⁻¹*r.u p)=1
  rw [mag_mul,z];exact e

theorem paid_one (g:Raw s t X Y W R) (h:Height s t X Y W) (d:Detects s t X F₀ L)
    (r₀:Fits t X W r) (z:stopped F₀ r) (u:Small s r 1):∀i∈s,Box (L*2) (r.v i):=by
  obtain ⟨S,j⟩:=r₀
  have a:Soft t X r.v S 2:=by
    intro e m i
    have x:=j e m i
    have v:=product (Array101.Reed.slope g h m) (u _ (Array101.Meadow.seen g m i))
    rw [←rad_box,←x]
    rw [show r.v (name i e)-(r.v (name i e)-(W e).1*r.u (name i e))=(W e).1*r.u (name i e) by grind]
    rw [Semiring.mul_one] at v;exact v
  exact d a (by grind) (fun i x=>by rw [z i x];unfold Box;grind)


/-- J may measure any rowwise/angular defect, including a density threshold
for the third divided difference. No assumption on the V-component is
imposed in the definition of a bad subspace. Pure vertical columns count. -/
def Refractory (s:List V) (J:(V→K)→Prop) (M:List (Mode V K)):Prop:=
  ∀w:List K,0<Slurry.load w M.length→
    (Quiet s (blend M w)→¬stopped s (blend M w)) ∧
    ∀c:K,Peak s (scale (blend M w) c)→J (scale (blend M w) c).u

theorem obstruction (g:Raw s t X Y W R) (h:Height s t X Y W) (d:Detects s t X F₀ L)
    {J₀:(V→K)→Prop} (q:Refractory s J₀ F₁) (v:∀r∈F₁,Fits t X W r)
    (n:F₀.length<F₁.length):
    ∃r:Mode V K,Fits t X W r ∧ Peak s r ∧ (∀i∈s,Box (L*2) (r.v i)) ∧ J₀ r.u:=by
  obtain ⟨w,p,zero⟩:=Slurry.collapse (fun i=>F₁.map (fun a=>a.v i)) (by simp) n
  have z:stopped F₀ (blend F₁ w):=zero
  have b:=blended v w
  have m:¬Quiet s (blend F₁ w):=by
    intro e
    apply (q w p).1 e
    obtain ⟨S,a⟩:=b
    have l:Lift t X (blend F₁ w).v (fun e=>(S e).1) (fun e=>(S e).2):=by
      intro j f i
      have:=a j f i
      rw [e _ (Array101.Meadow.seen g f i)] at this
      grind
    exact d.clean _ _ _ l z
  obtain ⟨c,k⟩:=scale_peak m
  have r:=(fits_linear _ _ _).scale_ok b c
  have y:stopped F₀ (scale (blend F₁ w) c):=by
    intro i j;change c*(blend F₁ w).v i=0;rw [z i j];grind
  exact ⟨_,r,k,paid_one g h d r y k.1,(q w p).2 c k⟩

theorem rank_bill (g:Raw s t X Y W R) (h:Height s t X Y W) (d:Detects s t X F₀ L)
    {J₀:(V→K)→Prop} (q:Refractory s J₀ F₁) (v:∀r∈F₁,Fits t X W r)
    (test:∀r:Mode V K,Fits t X W r→Peak s r→(∀i∈s,Box (L*2) (r.v i))→¬J₀ r.u):
    F₁.length≤F₀.length:=by
  apply Nat.le_of_not_gt
  intro e;obtain ⟨r,f,m,a,u⟩:=obstruction g h d q v e
  exact test r f m a u

end Compression
end Ridge
end
end Aperture101.Motion

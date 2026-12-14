import ApertureTin101
import ApertureHinge101
/- One algebraic velocity pair on a positive mass precludes a nontrivial infinitesimal gain. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

open Array101.Swift (Mark Separate High Target)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Wave (Strong)
open Glint
variable {o:Role} {J D:Nat} {R:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {C:∀n,Stage V K R J D m o n}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem changed {s:List V} {t:List (Quad V)} {g h:V→K} {p q:V}
    {D₀:Diff T} {E:Diff S} (j:Keeps D₀ E)
    (r:FrameGraph s t (point g h)) (in₀:∀i∈s,T (g i) ∧ T (h i))
    (m:Route t g (fun i=>D₀.fn (g i)) p q c):
    Route t g (fun i=>E.fn (g i)) p q c:=by
  induction m with
  | stay _=>exact .stay _
  | tack k _ ih=>
    apply Route.tack _ ih
    obtain ⟨e,l,i,o,u,rfl,rfl,ne,ne',a⟩:=k
    refine ⟨e,l,i,o,u,rfl,rfl,ne,ne',?_⟩
    rw [a]
    simp only [reportDiff,j (in₀ _ (designate r i e l)).1,j (in₀ _ (designate r o e l)).1,
      j (in₀ _ (designate r u e l)).1]

theorem assemble {s:List V} {t:List (Quad V)} {g h:V→K} {p:V} {w:Quad V→K×K}
    {f₁ f₂:ChartCoef K} {D₀:Diff T}
    (a:n<s.length) (r:Raw s t g h w R) (j:Strong s t J) (b:Base T)
    (in₀:∀i∈s,T (g i) ∧ T (h i))
    (l:Route t g (fun i=>D₀.fn (g i)) p p c) (nz:c≠0)
    (h₁:Active m 3 f₁) (h₂:Active m 3 f₂)
    (mass:s.length^2≤D*count t (oneCut D₀ m o g h f₁ f₂)):
    Nonempty (Stage V K R J D m o n):=by
  obtain ⟨E,u⟩:=grow_all (characteristic K) b D₀
  let core:=Array101.Hol.select t (oneCut D₀ m o g h f₁ f₂)
  refine ⟨⟨s,t,core,g,h,w,E,p,c,f₁,f₂,r,j,List.filter_sublist,a,mass,changed u r.gr in₀ l,
    nz,h₁,h₂,?_⟩⟩
  intro e v
  have k:=Array101.Abel.selected.mp v
  have i:=in₀ _ (designate r.gr o _ k.1)
  simpa only [oneCut,u i.1,u i.2] using k.2

theorem single_role (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (rp:0≤R) (J D m:Nat) (o:Role):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {p:V} {z:K},
      N≤s.length→Raw s t x y w R→Strong s t J→Base T→(∀p∈s,T (x p) ∧ T (y p))→
      Route t x (fun i=>D₀.fn (x i)) p p z→z≠0→
      ∀f₁ f₂:ChartCoef K,(∃j∈ilist m 3,f₁ j≠0)→(∃j∈ilist m 3,f₂ j≠0)→
      D*count t (oneCut D₀ m o x y f₁ f₂)<s.length^2:=by
  have no:∃n,¬Nonempty (Stage V K R J D m o n):=by
    apply Classical.byContradiction
    intro f
    have h:∀n,Nonempty (Stage V K R J D m o n):=fun n=>
      Classical.byContradiction (fun a=>f ⟨n,a⟩)
    exact block law cg bar cp rp (J:=J) (D:=D) (m:=m) (o:=o) (fun n=>Classical.choice (h n))
  obtain ⟨n,t⟩:=no
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro s T x y w S E p z a r j b h l v f₁ f₂ c d
  exact Nat.lt_of_not_ge (fun g=>t (assemble a r j b h l v c d g))

end Census

end
end Aperture101.Motion

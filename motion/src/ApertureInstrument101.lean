import ApertureFlight101
/- Nonzero closed-gain differential forbids simultaneous low-degree velocity equations on any dense three-role subtable. -/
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

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

open Array101.Pearl (xfield yfield)
variable {p:V} {f₁ f₂:Role→ChartCoef K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tangent_unrolled (r:Raw s t g h w' R) (all:∀p∈s,tangentSet M D₀ g h p):
    unrolled t g h (fun i=>D₀.fn (g i)) (fun i=>D₀.fn (h i)):=by
  refine ⟨fun i=>M.i*g i+M.j*h i,grant ?_,grant ?_,grant ?_⟩
  · intro e u
    refine ⟨M.i+M.j*(w' e).1,M.j*(w' e).2,?_⟩
    intro i
    rw [r.sh _ u _ (chosen i e)]; grind
  · intro e u
    refine ⟨M.a+M.b*(w' e).1,M.p+M.b*(w' e).2,?_⟩
    intro i
    dsimp only
    rw [(all _ (designate r.gr i e u)).1, r.sh _ u _ (chosen i e)]
    unfold Motor.X xfield
    grind
  intro e u
  refine ⟨M.c+M.d*(w' e).1,M.q+M.d*(w' e).2,?_⟩
  intro i
  dsimp only
  rw [(all _ (designate r.gr i e u)).2, r.sh _ u _ (chosen i e)]
  unfold Motor.Y yfield
  grind

def cutMotion (D₀:Diff T) (m k:Nat) (x y:V→K) (f₁ f₂:Role→ChartCoef K) (e:Quad V):Prop:=
  ∀i:Role,i≠.D→let p:=pick k i e;
    script m (f₁ i) [D₀.fn (x p),x p,y p]=0 ∧ script m (f₂ i) [D₀.fn (y p),x p,y p]=0

theorem live_route (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (J D k m:Nat) (dp:0<D):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {T:K→Prop} {D₀:Diff T} {p:V} {c:K},
      N≤s.length→Raw s t x y w R→Strong s t J→Base T→(∀p∈s,T (x p) ∧ T (y p))→
      Route t x (fun i=>D₀.fn (x i)) p p c→c≠0→
      ∀f₁ f₂:Role→ChartCoef K,
        (∀i:Role,i≠.D→∃j∈ilist m 3,f₁ i j≠0)→(∀i:Role,i≠.D→∃j∈ilist m 3,f₂ i j≠0)→
        D*count t (cutMotion D₀ m k x y f₁ f₂)<s.length^2:=by
  obtain ⟨N,v,f⟩:=rigid_field law cg bar cp R J D k m dp
  refine ⟨N,v,?_⟩
  intro s t x y w T D₀ p c n r j b pos h ne f₁ f₂ l q
  apply Nat.lt_of_not_ge
  intro a
  let o:=Array101.Hol.select t (cutMotion D₀ m k x y f₁ f₂)
  have i:o.Sublist t:=List.filter_sublist
  have e:cuts3 m f₁ k o x y (fun p=>D₀.fn (x p)):=
    ⟨l,fun _ t i h=>((select_in t).2 i h).1⟩
  have u:cuts3 m f₂ k o x y (fun p=>D₀.fn (y p)):=
    ⟨q,fun _ t i h=>((select_in t).2 i h).2⟩
  obtain ⟨M,k⟩:=f n r j b pos i a e u
  exact ne ((tangent_unrolled r k).closed h)

end
end Aperture101.Motion

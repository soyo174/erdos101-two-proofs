import ApertureBrig101
/- The two-height incidence test forces a scalar lift with a visible algebraic ray to be affine. -/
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

open Array101.Harp (Linear unit)
open Array101.Wave (Lift)
variable {z':V→K} {C E:Quad V→K} {f:ChartCoef K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expand_two {f:(Fin 2→K)→K} (h:Linear f) (q:Fin 2→K):
    f q=f (unit 0)*q 0+f (unit 1)*q 1:=by
  rw [h.dot_units]
  simp only [Array101.Harp.dot,Variation.tot,show List.finRange 2=[0,1] from rfl,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind

def duetHeights (x y:K) (i:Fin 2):=if i=0 then x else y

def plain (s:List V) (g h z:V→K):Prop:=∃l m n:K,∀i∈s,z i=l*g i+m*h i+n

theorem solid_two (r:Raw s t g h w' R) (l:2≤t.length) (p:¬plain s g h z'):
    firmRows g s (fun i=>duetHeights (h i) (z' i)):=by
  intro f hf a b u
  have e:∀i∈s,f (unit 0)*h i+f (unit 1)*z' i=a*g i+b:=by
    intro i mi
    have q:=u i mi
    rw [expand_two hf] at q
    exact q
  have j:f (unit 1)=0:=by
    apply Classical.byContradiction
    intro q
    apply p
    refine ⟨a*(f (unit 1))⁻¹, -f (unit 0)*(f (unit 1))⁻¹,b*(f (unit 1))⁻¹,?_⟩
    intro i mi
    have z:=e i mi
    grind
  obtain ⟨e₀,e₁,m₀,m₁,n⟩:∃e₀ e₁,e₀∈t∧e₁∈t∧e₀≠e₁:=by
    have nd:=r.gr.nd
    match t with
    | [] => simp at l
    | [_] => simp at l
    | d::c::s => exact ⟨d,c,by simp,by simp,fun q=>(List.nodup_cons.mp nd).1 (by simp [q])⟩
  have step:∀e'∈t,f (unit 0)*(w' e').1=a ∧ f (unit 0)*(w' e').2=b:=by
    intro e me
    apply dual_single r me
    intro o
    have t₀:=r.sh e me _ (chosen o e)
    have v:=u _ (designate r.gr o e me)
    rw [expand_two hf] at v
    change f (unit 0)*h (name o e)+f (unit 1)*z' (name o e)=_ at v
    grind
  obtain ⟨p₀,q₀⟩:=step e₀ m₀
  obtain ⟨p₁,q₁⟩:=step e₁ m₁
  have i:f (unit 0)=0:=by
    apply Classical.byContradiction
    intro h
    exact n (r.collision m₀ m₁ (Prod.ext (by grind) (by grind)))
  exact ⟨by grind,by grind,fun z=>by rw [expand_two hf];grind⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dualStack (r:Raw s t g h w' R) (q:Lift t g z' C E):
    stacked t g (fun i=>duetHeights (h i) (z' i))
      (fun e=>duetHeights (w' e).1 (C e)) (fun e=>duetHeights (w' e).2 (E e)):=by
  intro i e me o
  by_cases l:i=0
  · simp only [duetHeights,l,if_true]
    exact r.sh _ me _ (chosen o e)
  simp only [duetHeights,if_neg l]
  exact q e me o

def firstReg (r:Register (Fin 2)→K):=r (.inr none)
def northReg (r:Register (Fin 2)→K):=quay r none 0
def rayReg (r:Register (Fin 2)→K):=quay r none 1

def rayLog (n:Nat) (f:ChartCoef K) (u a b i j v c:K) (T:K→K→K) (x y z:K):=
  script n f [rayComponent u a b i j v c x y (T x y) z,x,y]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ray_test (n:Nat) (f:ChartCoef K) (u a b i j v c:K) {T:K→K→K}
    (tt:T=(fun x _=>x) ∨ T=(fun _ y=>y)):
    Tint (0+n*4+n*4+n*4) (fun r=>
      rayLog n f u a b i j v c T (firstReg r) (northReg r) (rayReg r)):=by
  have o:Tint 2 (@firstReg K):=(Tint.coord _).raise (by decide)
  have l:Tint 2 (@northReg K _):=Tint.quay _ _
  have h:Tint 2 (@rayReg K _):=Tint.quay _ _
  have k:Tint 2 (fun r=>T (firstReg r) (northReg r)):=by
    rcases tt with rfl|rfl
    · exact o
    exact l
  exact Tint.triplet _ _ (Tint.axis_test u a b i j v c o l k h)
    (o.raise (by decide)) (l.raise (by decide))

theorem ray_escape (r:Raw s t g h w' R) (l:2≤t.length) (g0:Lift t g z' C E)
    (pack:∀{Z:V→Fin 2→K}{C E:Quad V→Fin 2→K},
      stacked t g Z C E→firmRows g s Z→regularSet (0+n*4+n*4+n*4) k D s t g C E)
    (den:s.length^2≤D*t.length)
    (u a b i j v c:K) {T:K→K→K} (tt:T=(fun x _=>x) ∨ T=(fun _ y=>y))
    (pos:v≠0 ∨ c≠0) (nf:∃l∈ilist n 3,f l≠0)
    (hit:∀e∈t,let p:=pick k .A e;rayLog n f u a b i j v c T (g p) (h p) (z' p)=0):
    plain s g h z':=by
  apply Classical.byContradiction;intro evil
  let p (r:Register (Fin 2)→K):=rayLog n f u a b i j v c T (firstReg r) (northReg r) (rayReg r)
  have once:∃r,p r≠0:=by
    obtain ⟨x,y,z,e⟩:=axis_alive u a b i j T (by
      intro x y;rcases tt with rfl|rfl <;> simp) nf pos
    refine ⟨rack3 (fun _=>0) (duetHeights y z) x 0 0,?_⟩
    simpa only [p,firstReg,northReg,rayReg,quay,rack3,duetHeights,
      Semiring.zero_mul,show ∀a:K, 0+a=a from by intros;grind,if_true,show (1:Fin 2)≠0 from by decide,
      if_false,rayLog] using e
  have small:=pack (dualStack r g0) (solid_two r l evil) p (ray_test n f u a b i j v c tt) once
  apply Nat.not_le_of_lt small
  unfold count
  rw [List.filter_eq_self.mpr]
  · exact den
  intro e me
  apply _root_.decide_eq_true
  have ho (o:Role):=r.sh _ me _ (chosen o e)
  have y0:h (pick k .A e)=(w' e).1*g (pick k .A e)+(w' e).2:=ho _
  have z0:z' (pick k .A e)=C e*g (pick k .A e)+E e:=g0 _ me _
  have ey:=hit _ me
  dsimp only at ey
  rw [y0,z0] at ey
  exact ey

end
end Aperture101.Motion

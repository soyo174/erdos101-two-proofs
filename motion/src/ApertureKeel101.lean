import ApertureCarnet101
import ApertureNectar101
/- A limiting frozen angle must be exactly the exceptional angle selected by nectar. -/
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

theorem next_spin (k:Nat) (i:Role): go (spinRole k i) = spinRole k (go i) := by
  induction k with
  | zero => rfl
  | succ k ih=>simp only [spinRole,ih]

theorem is_hit (e:Quad V) (i:Role): Hit dots e (name i e):=by
  cases i <;> simp [Hit,dots,name]

theorem iced (cp:Supremum K) (a:Spray free R (ledger k δ P) J I₀ t g h w' X Y Z)
    (e:Quad V) (he:e∈t) :
    g (pick k .D e)=δ:=by
  apply same_limit (a.sample.slope e he _ (is_hit e _)) _ rfl
  intro d dp
  obtain ⟨n,p⟩:=tiny_after cp dp
  exact free.more (free.both a.native_chart
    (free.tails (P:=fun i=>n≤i) ⟨n,fun i m=>m⟩)) fun i h=>by
      obtain ⟨⟨_,_,_,q⟩,m⟩:=h
      exact (ledger_iff.mp (q e he)).1.widen (Std.le_of_lt (p i m))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem screen_const (a:K) : ScreenPoly K 1 (fun _ _=>a):=by
  simpa [Semiring.pow_zero,Semiring.mul_one] using ScreenPoly.mono (d:=1) a 0 0 (by decide)

def axis (j:Trio) (δ:K) (i:Trio) (_ _:K):K:=
  if i=j then 1 else if i=(0,0,0) then -δ else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem invariant (δ:K) (j:Trio) (m:j∈cube 2) : living 2 1 (axis j δ):=by
  exact ⟨fun i _=>screen_const _,j,m,0,0,by simp [axis]; grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem visit {i o:Role} (ne:i≠o) (δ:K):
    ∃G:Trio→K→K→K,living 2 1 G ∧
      ∀ (u:Role→K),u i=δ→∀x y:K,
        prism 2 (fun j=>G j x y) (u (go o)) (u (go (go o))) (u (go (go (go o))))=0:=by
  have e:i=go o ∨ i=go (go o) ∨ i=go (go (go o)):=by cases i <;> cases o <;> simp_all [go]
  rcases e with rfl|rfl|rfl
  · refine ⟨_,invariant δ (0,0,1) (in_cube.mpr ⟨by decide,by decide,by decide⟩),?_⟩
    intro u z x y
    simp [prism,stripe,axis,z]
    <;> grind
  · refine ⟨_,invariant δ (0,1,0) (in_cube.mpr ⟨by decide,by decide,by decide⟩),?_⟩
    intro u z x y
    simp [prism,stripe,axis,z]
    <;> grind
  refine ⟨_,invariant δ (1,0,0) (in_cube.mpr ⟨by decide,by decide,by decide⟩),?_⟩
  intro u z x y
  simp [prism,stripe,axis,z]
  <;> grind

theorem found {o:Role} {L:Trio→K→K→K} (p:0<η)
    (z:prism q (fun i=>L i (w' e').1 (w' e').2)
       (g (name (go o) e')) (g (name (go (go o)) e')) (g (name (go (go (go o))) e'))=0)
    (j:Trio) (m:j∈cube q):instanceAt g w' q η o L e':=by
  refine ⟨j,m,?_⟩
  rw [z]
  have b:0≤magnitude (L j (w' e').1 (w' e').2):=by unfold magnitude;split <;> grind
  have := OrderedRing.mul_nonneg (Std.le_of_lt p) b
  unfold Box
  grind

theorem select_frozen (cp:Supremum K)
    (a:Spray free R (ledger k δ P) J I₀ t g h w' X Y Z)
    (h₁:0<η) (u:evasion g w' t i' 2 1 1 η): i'=spinRole k .D:=by
  apply Classical.byContradiction
  intro n
  obtain ⟨G,q,y⟩:=visit (Ne.symm n) δ
  have v(e)(he:e∈t):instanceAt g w' 2 η i' G e:=
    found h₁ (y (fun r=>g (name r e)) (iced cp a e he) _ _) (0,0,0)
      (in_cube.mpr ⟨by decide,by decide,by decide⟩)
  have b:=u G q
  unfold count at b
  rw [List.filter_eq_self.mpr (fun e h=>decide_eq_true (v e h))] at b
  omega

def Shipment (V:Type) (R δ:K) (k J:Nat) : Prop :=
  ∃P:Nat→K×K→Jet K,∀Q n d:Nat,∃η:K,0<η ∧ ∀I N:Nat,∃t:List (Quad V),∃g h w X Y Z,
     N<t.length ∧ Spray free R (ledger k δ P) J I t g h w X Y Z ∧
     evasion g w t (spinRole k .D) n d Q η

theorem shipment (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H) (p:inclined V k H δ) :
    ∃J:Nat,0<J ∧ Shipment V (B:K) δ k J:=by
  obtain ⟨D,dp,r⟩:=Array101.Rill.focused law bar cp g p
  obtain ⟨P,y⟩:=ledger_flow (supply cp dp r p)
  obtain ⟨J,h,z,w⟩:=nectar law cg bar cp b y
  obtain ⟨_,ep,t⟩:=w 1 2 1
  obtain ⟨_,_,_,_,_,_,_,_,s,f⟩:=t 0 0
  rw [select_frozen cp s ep f] at w
  exact ⟨J,h,P,w⟩

end
end Aperture101.Motion

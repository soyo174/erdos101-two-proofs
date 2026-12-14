import ApertureBeamTrim101
/- Fix the common range of log costs before choosing any second template size. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Beacon
open Ridge Ridge.Hull Meridian
open Ridge.Compression (Mode Fits)
open Array101.Swift (Pen Know)
open CapAD101 (Quad)
open Array101.Harp (Scalar)
open Net (Shines)
variable {s:List V} {t:List (Quad V)} {X Y Z:V→K} {W:Quad V→K×K} {p q f:V} {e:Quad V}
variable {P Q:Pen K} {G:Pen K→V→K} {A:Ultra}

open Array101.Harp (Key Space Dark)
open Variation (tot)
variable {D:(V→K)→Prop} {u:List V} {α β:Quad V→Role→K} {f g:V→K}
  {L:V→V→K} {p q r₀:V} {i₀:Role} {a₀ b₀:K}

open Array101.Palette (Book Tree Agree off off_eq)
variable {O:K→Prop} {h j₀:V→K}
variable {B M E:Type} {book:Book V M B} {s₁:List V} {t₁:List (Quad V)}
  {Z₁:V→K} {F:List V}

variable {table:Book V (Quad V) B} {A₀:B→V→K} {b:B} {g₀ h₀:E} {tree:Tree table E}

open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Chime (Echoes unlock)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {R:K} {d₀:Nat}

open Array101.Palette (RankGrid)
open Array101.Palette.Scale (Orchard rate)
open Aperture101.Burst.Meter (Boards)
open Array101.Palette.Scale (zeta stars)


open Net (rad)
variable {c₀:K}

variable {J J₁ J₂:KeysOf l} {v₁:Dial (Home l)}

def Discount (J:KeysOf l) (x:K):Prop:=
  ∀a:K,Home l a→∃u:K,LocalUnit l u ∧
    (a≠0→∀v∈J,rad (v.read (a*u))≤x)

theorem Fund.reprice (a:Fund s t X Z f l) (p:Discount J x):
    ∃Z':V→K,Fund s t X Z' f l ∧ ∀i∈s,∀v∈J,rad (v.read (Z' i*f i))≤x:=by
  have x₀ (i:V):=p _ (a.made i)
  let g:=fun i=>(x₀ i).choose
  have y (i:V):LocalUnit l (g i):=(x₀ i).choose_spec.1
  have z:∀i,g i≠0:=fun i=>(y i).2.1
  have eq (i:V):Z i*g i*f i=Z i*f i*g i:=by grind
  let Z':=fun i=>Z i*g i
  have h:∀i,Z' i≠0:=by
    intro i
    have :=a.cash.tagged.1 i
    have :=z i
    unfold Z';grind
  have b:∀e∈t,∀i j k:Role,Ratio X (name i e) (name j e) (name k e)≠0→
      LocalUnit l (charge X Z' (name i e) (name j e) (name k e)):=by
    intro e m i j k n
    rw [charge_twist a.cash.tagged.1 z (fun _=>rfl)]
    exact (a.exact_price _ m _ _ _ n).mul ((y _).mul (y _).inv)
  refine ⟨Z',⟨⟨⟨h,?_⟩,a.cash.diff⟩,b,a.scalar,?_,?_⟩,?_⟩
  · intro e m i j k
    by_cases o:Ratio X (name i e) (name j e) (name k e)=0
    · rw [charge,o,Semiring.zero_mul];exact (basisHome l).zero
    exact (b _ m _ _ _ o).1
  · intro i
    unfold Z';rw [eq]
    exact (basisHome l).mul (a.made _) (y _).1
  · intro i m
    unfold Z';rw [eq]
    have :=a.nonzero _ m
    have :=z i
    grind
  intro i m v r
  unfold Z';rw [eq]
  exact (x₀ i).choose_spec.2 (a.nonzero _ m) v r

def Ticket (X Z:V→K) (l:List K) (e:Quad V):Prop:=
  ∀i j k:Role,charge X Z (name i e) (name j e) (name k e)≠0→
     charge X Z (name i e) (name j e) (name k e)∈l

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fund.ticket (a:Fund s t X Z f l) (m:e∈t)
    (q:quietPrice X Z J x e)
    (h:∀w:K,LocalUnit l w→(∀v∈J,rad (v.read w)≤x)→w∈r):Ticket X Z r e:=by
  intro i j k u
  have y:Ratio X (name i e) (name j e) (name k e)≠0:=by
    intro z;rw [charge,z,Semiring.zero_mul] at u;contradiction
  exact h _ (a.exact_price _ m _ _ _ y) (q _ _ _ u)


theorem tickets (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (rp:0≤R) (hd:0<d) (ar:ProperBox J):
    ∃N:Nat,0<N ∧ ∀M:Nat,∃r:List K,
      ∀{s:List V} {t:List (Quad V)} {X Z f:V→K},Fund s t X Z f l→
      ∃Z':V→K,(∀i,Z' i≠0) ∧
      ∀{s₁:List V} {t₁:List (Quad V)} {Y:V→K} {W:Quad V→K×K},
        s₁⊆s→t₁⊆t→N≤s₁.length→s₁.length≤M→Raw s₁ t₁ X Y W R→Strong s₁ t₁ d→
        Hull.Full t₁ X Y W→∃e∈t₁,Ticket X Z' r e:=by
  obtain ⟨L,g,C,_,q⟩:=ar.round
  obtain ⟨N,hn,u⟩:=renew law cg bar cp R d ((2*d+1)*L.length+1) rp hd (basisHome l)
  refine ⟨N+2,by omega,?_⟩
  intro M
  obtain ⟨j,c,k⟩:=u M
  obtain ⟨B,_,b⟩:=Dial.rates L j
  obtain ⟨r,h⟩:=g (B+(roomFee M B+2*C))
  refine ⟨r,?_⟩
  intro s t X Z f a
  obtain ⟨Z',a₀,h₀⟩:=a.reprice q
  refine ⟨Z',a₀.cash.tagged.1,?_⟩
  intro s₁ t₁ Y W m₁ m₂ y z v₁ v₂ p
  have x₀:=a₀.cash.sub m₂
  have o:=k (by omega) z v₁ v₂ p x₀
  have s₀:Scalar t₁ X f:=by
    obtain ⟨o,p,h⟩:=a₀.scalar
    exact ⟨o,p,fun _ i=>h _ (m₂ i)⟩
  obtain ⟨e,i,w⟩:=o.witness (basisHome l) (fun _ a=>(c _ a).1) x₀ z b v₁ s₀
    (fun _ _=>a₀.made _) (fun _ i=>a₀.nonzero _ (m₁ i)) (fun _ i=>h₀ _ (m₁ i))
    v₂ (by omega)
  exact ⟨e,i,a₀.ticket (m₂ i) w h⟩

end Beacon
end
end Aperture101.Motion

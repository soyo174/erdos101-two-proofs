import ApertureBeamExit101
/- One gauge works for all bounded choices of template strength, before passing to the next sequence. -/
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

open CapViewAD101 (point)
open CapVal101 (XYZ wedge)

open Array101.Hol (count select select_in)

variable {θ:Nat→Nat}

def WindowFee (V:Type) (J:KeysOf l) (C R:K) (d N M:Nat) (r:List K):Prop:=
  ∀{s:List V} {t:List (Quad V)} {X Z f:V→K},Fund s t X Z f l→
    (∀i∈s,∀v∈J,Net.rad (v.read (Z i*f i))≤C)→
    ∀{s₁:List V} {t₁:List (Quad V)} {Y:V→K} {W:Quad V→K×K},
      s₁⊆s→t₁⊆t→N≤s₁.length→s₁.length≤M→Raw s₁ t₁ X Y W R→Strong s₁ t₁ d→
      Hull.Full t₁ X Y W→∃e∈t₁,Ticket X Z r e

theorem fees (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R C:K) (d:Nat) (rp:0≤R) (hd:0<d) (g:ProperBox J):
    ∃N:Nat,∀M:Nat,∃r:List K,WindowFee V J C R d N M r:=by
  obtain ⟨N,hn,u⟩:=renew law cg bar cp R d ((2*d+1)*J.length+1) rp hd (basisHome l)
  refine ⟨N+2,?_⟩
  intro M
  obtain ⟨j,c,k⟩:=u M
  obtain ⟨B,_,b⟩:=Dial.rates J j
  obtain ⟨r,h⟩:=g (B+(roomFee M B+2*C))
  refine ⟨r,?_⟩
  intro s t X Z f a₀ h₀ s₁ t₁ Y W m₁ m₂ y z v₁ v₂ p
  have x₀:=a₀.cash.sub m₂
  have o:=k (by omega) z v₁ v₂ p x₀
  have s₀:Scalar t₁ X f:=by
    obtain ⟨o,p,h⟩:=a₀.scalar
    exact ⟨o,p,fun _ i=>h _ (m₂ i)⟩
  obtain ⟨e,i,w⟩:=o.witness (basisHome l) (fun _ a=>(c _ a).1) x₀ z b v₁ s₀
    (fun _ _=>a₀.made _) (fun _ i=>a₀.nonzero _ (m₁ i)) (fun _ i=>h₀ _ (m₁ i))
    v₂ (by omega)
  exact ⟨e,i,a₀.ticket (m₂ i) w h⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem WindowFee.enlarge {l₀:List K} (h:WindowFee V J x R d₀ n m r) (w:r⊆l₀):
    WindowFee V J x R d₀ n m l₀:=by
  intro s t X Z f a g s₁ t₁ Y W m₁ m₂ y z v₁ v₂ p
  obtain ⟨e,i,k⟩:=h a g m₁ m₂ y z v₁ v₂ p
  exact ⟨_,i,fun _ _ _ u=>w (k _ _ _ u)⟩

theorem clock (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R C:K) (rp:0≤R) (g:ProperBox J):
    ∃θ:Nat→Nat,∀k:Nat,∃r:List K,∀d:Nat,0<d→d≤k→WindowFee V J C R d (θ d) k r:=by
  have a (d:Nat):∃N:Nat,0<d→∀M:Nat,∃r:List K,WindowFee V J C R d N M r:=by
    by_cases e:0<d
    · obtain ⟨N,p⟩:=fees law cg bar cp R C d rp e g
      exact ⟨_,fun _=>p⟩
    exact ⟨0,fun z=>(e z).elim⟩
  let θ:=fun d=>(a d).choose
  refine ⟨θ,?_⟩
  intro k
  have aux (j:Nat):∃r:List K,∀d:Nat,0<d→d≤j→WindowFee V J C R d (θ d) k r:=by
    induction j with
    | zero=>exact ⟨[],fun d h e=>by omega⟩
    | succ j ih=>
      obtain ⟨u,b⟩:=ih
      obtain ⟨v,h⟩:=(a (j+1)).choose_spec (by omega) k
      refine ⟨u++v,?_⟩
      intro d p q
      by_cases t:d≤j
      · exact WindowFee.enlarge (b d p t) (fun _ m=>List.mem_append.mpr (.inl m))
      have :d=j+1:=by omega
      subst d
      exact WindowFee.enlarge h (fun _ m=>List.mem_append.mpr (.inr m))
  exact aux k

end Beacon
end
end Aperture101.Motion

import PaletteCards101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101
open Variation hiding dot
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}

open Array101.Harp (dot dot_linear Scalar)
variable {bb:Quad V→Piece V} {deck:List (Quad V×Piece V)}
    {card:Quad V×Piece V→List (Quad V)}
variable {G₁ G₂:V→Fin m→K} {β γ ζ ξ : K}

open Motion.Foyer (Shadow Pillars Thick Unwinds raw_chart rigid)
open Germ (Ultra)
variable {π:Motion.Beacon.Sample V K} {f:Nat→Ridgeway V K} {c₀:Nat→Piece V}
  {p₀:Nat→K} {YY:Nat→V→K} {WW:Nat→Quad V→K×K} {α:Ultra}

open Array101.Ripple (Soft)
open Germ (Follows bounded same_limit)
open Motion.Foyer (Reads Faint)
open Motion.Ridge.Hull (Chart Seen)
variable {XX:Nat→V→K} {Z₀:Nat→V→Fin m→K} {zz:Nat→V→K} {z₁:V→K}

open Motion.Ridge.Compression (Mode)
open Motion.Foyer (Flicker)
variable {seat:Nat→Quad V} {wave:Nat→Mode V K}
    {φ:Nat→Nat→V} {q₀:Mold K}

open Motion.Beacon (rename renamed)
open Motion.Ridge.Hull (move Size)
open Array101.Chime (depth)
variable {MM:Nat→Fin m→K} {η₁:K}



variable {Q P₀ M₀ b₀ i₀ v₀ : Nat} {value:Piece V→Nat}

variable {p : Point}

open Array101.Hol.Physical (Barrier Cages)
open Array101.Abel (NoCode)
open Motion.Foyer (independent pins_test soft_total)
variable {g₀ h₀:Nat}

variable {L₀ G₀:Nat}

variable {J₁ gross:Nat} {cuts₀:Piece V→Point→List (Piece V)} {take₀:Piece V→Piece V→Prop}

variable {w₀:Runway π A H Q H₀}

variable {Δ : Nat}

variable {β₀ η₀ ε₀:K} {c':Piece V}

open Meridian (tiny tiny_pos tiny_follows)
variable {Z₂:V→Fin (m+3)→K} {Z₃:Nat→V→Fin (m+3)→K} {cs:Nat→Piece V}

variable {ws:Nat→Runway π A H Q H₀} {tick₀:Nat→Piece V→Nat}
  {duty:K→Nat→Piece V→Piece V→Prop}

variable {J₀:Nat} {hot:Piece V→Prop}

open Array101
open Array101.Reed (Height low diff product linked lift_y tall gain crossLift room)
open Array101.Wave (Lift Normed z_link)
open Array101.Hol (yes total_plus total_mono count_total)
open Array101.Abel (selected)
open Meridian (role_distinct)
variable {U₁ V₁:V→K} {S₁:Quad V→K×K} {j₁:Role}

open Array101.Reed (altitude datum elevate)
variable {ss:Nat→List V} {tt:Nat→List (Quad V)}
  {YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}
variable {coord₁ coord₂ coord₃:Nat→V→K} {ρ₁ ρ₂ ρ₃:V→K} {r₁:Mode V K}

variable {dir:Nat→Quad V→V→Fin k→K} {dir₀:Quad V→V→Fin k→K}

variable {cards:List (List (Quad V))}

/-- Accounting for two prunings and the small-card threshold.
z is the parent width squared, C bounds both the listener
population squared and the raw number of marks in these units. -/
theorem quarter_cards {D J z n k m C G M T u E P S c:Nat}
    (good:0<G) (np:0<n) (kp:0<k)
    (pop:E≤C*z) (marks:P≤C*z) (small:M≤D)
    (first:4*J*4*C≤G) (second:4*J*C*(u*(9*D))≤n)
    (last:4*J*m*(9*D)*T*C≤k*k)
    (over:z<J*S)
    (bill:n*(k*k)*S ≤ n*(k*k)*c+
        n*(k*k)*(4*E/G)+(k*k)*(E*(u*(9*M)))+
        (n*m*(9*M))*(T*P)) : z≤4*J*c := by
  have q:=Nat.mul_le_mul_left 9 small
  have a:4*J*(4*E/G)≤z:=by
    apply Nat.le_of_mul_le_mul_left _ good
    calc
      _ = 4*J*(4*E/G*G) := by ac_rfl
      _ ≤ 4*J*(4*(C*z)) := Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ pop))
      _ = 4*J*4*C*z := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ first
  have b:4*J*(E*(u*(9*M)))≤n*z:=by
    calc
      _ ≤ 4*J*(C*z*(u*(9*D))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pop
        (Nat.mul_le_mul_left _ q))
      _ = 4*J*C*(u*(9*D))*z := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ second
  have l:4*J*((n*m*(9*M))*(T*P))≤n*(k*k)*z:=by
    calc
      _ ≤ 4*J*((n*m*(9*D))*(T*(C*z))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ q) (Nat.mul_le_mul_left _ marks))
      _ = n*(4*J*m*(9*D)*T*C)*z := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ last)
  have e:=Nat.mul_le_mul_left (4*J) bill
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,
    show 4*J*(n*(k*k)*S)=4*(n*(k*k)*(J*S)) by ac_rfl,
    show 4*J*(n*(k*k)*c)=n*(k*k)*(4*J*c) by ac_rfl,
    show 4*J*(n*(k*k)*(4*E/G))=n*(k*k)*(4*J*(4*E/G)) by ac_rfl,
    show 4*J*(k*k*(E*(u*(9*M))))=k*k*(4*J*(E*(u*(9*M)))) by ac_rfl] at e
  have p:=Nat.mul_pos np (Nat.mul_pos kp kp)
  have i:=Nat.mul_lt_mul_of_pos_left over p
  have j:=Nat.mul_le_mul_left (n*(k*k)) a
  have y:=Nat.mul_le_mul_left (k*k) b
  rw [show k*k*(n*z)=n*(k*k)*z by ac_rfl] at y
  apply Nat.le_of_mul_le_mul_left _ p
  omega

theorem card_count {d r C : Nat} (dp:0<d) : C*r/(r/d+1)≤C*d := by
  apply Nat.div_le_of_le_mul
  have h:=Nat.lt_mul_div_succ r dp
  apply Nat.le_trans (Nat.mul_le_mul_left C (Nat.le_of_lt h))
  exact Nat.le_of_eq (by ac_rfl)

theorem card_square {E C z:Nat} (p:E≤C*z) : E*E≤C*C*(z*z):=by
  simpa only [show C*z*(C*z)=C*C*(z*z) by ac_rfl] using Nat.mul_le_mul p p

theorem costPair.mono {b:Nat} (h:M≤b) : costPair A n M≤costPair A n b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))

/-- The three numbers are chosen without either the accuracy requests
or the minimum page size. D is the upper bound on the number of
children per grid cell and C bounds the listener roster. -/
structure SplitRate (A C D J G n B:Nat) : Prop where
  positive : 0<B
  gp : 0<G
  np : 0<n
  first : 4*J*4*(C*C)≤G
  second : 4*J*(C*C)*(strips A (flap A)*(9*D))≤n
  bill : C*C*(4*J)≤B
  square : n*n≤B
  cost : costPair A n D≤B

theorem fix_rates (A C D J:Nat) : ∃G n B:Nat, SplitRate A C D J G n B:=by
  let G:=4*J*4*(C*C)+1
  let n:=4*J*(C*C)*(strips A (flap A)*(9*D))+1
  let B:=C*C*(4*J)+ n*n + costPair A n D + 1
  exact ⟨G,n,B,by unfold B G n;constructor <;> omega⟩

theorem SplitRate.cover {C S a c b j E P T:Nat}
    (p:SplitRate A C D J₀ G n B₀)
    (x:a≤C*b) (y:E≤C*b) (z:P≤E*E)
    (l:M≤D) (kp:0<k) (k₀:4*J₀*m*(9*D)*T*(C*C)≤k*k)
    (loss:b*b<J₀*S) (tax:G*(S-j)≤4*(E*E))
    (paid:n*(k*k)*j ≤ n*(k*k)*c+(k*k)*(E*E*(strips A (flap A)*(9*M)))+
        (n*m*(9*M))*(T*P)) :
    a*a≤B₀*c := by
  have q:=card_square y
  have h:=Nat.sub_le_iff_le_add.mp
    ((Nat.le_div_iff_mul_le p.gp).mpr (by rw [Nat.mul_comm];exact tax))
  have z':=Nat.mul_le_mul_left (n*(k*k)) h
  rw [Nat.mul_add] at z'
  have low: b*b≤4*J₀*c:=by
    apply quarter_cards p.gp p.np kp q (Nat.le_trans z q) l p.first p.second k₀ loss
    exact Nat.le_trans z' (by
      have v:=Nat.add_le_add_right paid (n*(k*k)*(4*(E*E)/G))
      omega)
  apply Nat.le_trans (card_square x)
  exact Nat.le_trans (Nat.mul_le_mul_left _ low)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ p.bill)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.quarter_cards
#print axioms Aperture101.Burst.Meter.card_count
#print axioms Aperture101.Burst.Meter.card_square
#print axioms Aperture101.Burst.Meter.costPair.mono
#print axioms Aperture101.Burst.Meter.fix_rates
#print axioms Aperture101.Burst.Meter.SplitRate.cover
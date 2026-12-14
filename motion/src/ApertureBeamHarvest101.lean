import ApertureBeamReturn101
import PaletteBoards101
/- One genuine nonvanishing scalar with values in the fixed field after path transport; supplied directly by the common-stamp Boards interface. -/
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


structure Fund (s:List V) (t:List (Quad V)) (X Z f:V→K) (l:List K) : Prop where
  cash:Cash t X Z (Gen (Ground K) l)
  exact_price:∀e∈t,∀i j k,Ratio X (name i e) (name j e) (name k e)≠0→
    LocalUnit l (charge X Z (name i e) (name j e) (name k e))
  scalar:Scalar t X f
  made:∀p,Gen (Ground K) l (Z p*f p)
  nonzero:∀p∈s,Z p*f p≠0

theorem Regulated.fund (a:Regulated (·∈t) X l)
    (m:∀e∈t,X e.b-X e.a≠0) (s:List V):∃Z f,Fund s t X Z f l:=by
  let Z:=pathscale (·∈t) X
  have c:Cash t X Z (Gen (Ground K) l):=by
    refine ⟨⟨a.scaled.1,?_⟩,m⟩
    intro e r i j k
    by_cases h:Ratio X (name i e) (name j e) (name k e)=0
    · rw [charge,h,Semiring.zero_mul];exact (Gen.base _ _).zero
    exact (a.scaled.2 e r i j k h).1
  obtain ⟨f,r,g,n⟩:=c.realize (Gen.base _ _) s
  exact ⟨_,_,c,a.scaled.2,r,g,n⟩

abbrev quota (A H D:Nat) := Aperture101.Burst.Meter.order A H D
abbrev firstSize (A H D:Nat) := Aperture101.Burst.Meter.unit (quota A H D) D

theorem harvest (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d A H D:Nat) (rp:0≤R) (hd:0<d) :
    ∃N:Nat,0<N ∧ ∀h:Nat,N≤h→∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B:Type} {table:Book V (Quad V) B} {s s₀:List V} {t t₀:List (Quad V)}
      {X Y X₀ Y₀:V→K} {W W₀:Quad V→K×K} {L:List B},
      Boards s₀ t₀ X₀ Y₀ W₀ table L s A H D h→(∀b:B,b∈L)→
      table.z=zeta (quota A H D)→stars (quota A H D)+quota A H D*quota A H D*h≤s.length→
      (∀b,Raw (table.sh b) (table.rows b) X Y W R)→
      (∀b,Strong (table.sh b) (table.rows b) d)→
      (∀b,Hull.Full (table.rows b) X Y W)→(∀b,table.rows b⊆t)→
      (∀b,Echoes s t (table.sh b) (table.rows b) X)→
      ∃q:List (Quad V),q.Sublist (L.flatMap table.rows) ∧ q⊆t ∧ q.Nodup ∧
        s.length*s.length<rate (quota A H D)*q.length ∧ Regulated (·∈q) X l ∧
        ∃Z f,Fund s q X Z f l:=by
  let C:=quota A H D
  obtain ⟨N,hn,k⟩:=regulate law cg bar cp R d (zeta C) rp hd (by unfold zeta;omega)
  refine ⟨N+D*N+firstSize A H D,by omega,?_⟩
  intro h sz
  obtain ⟨l,w,j⟩:=k (D*h)
  refine ⟨l,w,?_⟩
  intro B table s s₀ t t₀ X Y X₀ Y₀ W W₀ L a seen z big raw st f sub eq
  have r:Ready table s t X Y W R d (zeta C) N (D*h):=by
    refine ⟨z,raw,st,?_,fun b=>(a.sizes b (seen b)).2,f,sub,eq⟩
    intro b
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (show D*N≤h by omega)
      (a.sizes b (seen b)).1) a.scale
  obtain ⟨q,m,c,T,v⟩:=a.supply (show firstSize A H D≤h by omega) (Nat.le_of_eq z.symm) big
  have g:Regulated (·∈q) X l:=(j r (fun b=>a.active b (seen b)) T).restrict (fun _ m=>v _ m)
  refine ⟨q,m,fun _ k=>(v _ k).elim fun _ i=>sub _ i,m.nodup a.clean,c,g,g.fund ?_ _⟩
  intro e i
  obtain ⟨j,u⟩:=v e i
  exact Hull.distinct (raw _).gp u

end Beacon
end
end Aperture101.Motion

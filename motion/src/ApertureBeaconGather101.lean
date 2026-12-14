import ApertureBeaconForest101
import PaletteLedger101
/- The actual palette harvest furnishes many rows whose single gauge lies in the fixed arithmetic unit group. -/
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

theorem regulate (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (hz:0<z) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B E:Type} {table:Book V (Quad V) B} {s:List V} {t:List (Quad V)}
      {X Y:V→K} {W:Quad V→K×K}, Ready table s t X Y W R d z N M→
      (∀b,table.sh b⊆s)→∀y:Tree table E,Regulated (Marked y) X l:=by
  obtain ⟨N,h,k⟩:=lists law cg bar cp R d z rp hd hz
  obtain ⟨n,_,C,c,p⟩:=Array101.Wave.force law cg bar cp R d (2*z) rp hd (by omega)
  refine ⟨N+n,by omega,?_⟩
  intro M
  obtain ⟨l,w,u⟩:=k M
  refine ⟨l,w,?_⟩
  intro B E table s t X Y W g sub y
  have r:Ready table s t X Y W R d z N M:=
    {g with low:=fun b=>Nat.le_trans (Nat.le_add_right ..) (g.low b)}
  obtain ⟨A₀,a⟩:=u r
  refine a.regulate (s₀:=s) ⟨Array101.Harp.scalar _ _,scalar_one t X,sub,
    fun b=>(g.echo b).1,?_⟩ y
  intro b F i nd m
  rw [g.zeta] at m
  have v:n≤(table.sh b).length:=Nat.le_trans (Nat.le_add_left ..) (g.low b)
  exact unlock (p v (g.raw b) (g.strong b)) (by grind) i nd (Nat.le_of_lt m)

theorem gather (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (hz:0<z) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B I:Type} {table:Book V (Quad V) B} {s:List V} {t j:List (Quad V)}
      {X Y:V→K} {W:Quad V→K×K} {L:List B} {g:List (RankGrid V (Quad V) I)}
      {a b:Quad V→V} {x y:Quad V→Nat} {host:Quad V→B} {C size J:Nat},
    Ready table s t X Y W R d z N M→(∀b,table.sh b⊆s)→
    Orchard table j s L g a b x y host C size J→
    ∃q:List (Quad V),q.Sublist j ∧ q⊆t ∧ s.length*s.length<rate C*q.length ∧
      Regulated (·∈q) X l:=by
  obtain ⟨N,h,k⟩:=regulate law cg bar cp R d z rp hd hz
  refine ⟨N,h,?_⟩
  intro M
  obtain ⟨l,w,p⟩:=k M
  refine ⟨l,w,?_⟩
  intro B I table s t j X Y W L g a b x y host C size J r u o
  obtain ⟨q,m,sz,T,_,v⟩:=o.harvest
  exact ⟨q,m,fun _ b=> (v _ b).elim fun i e=>r.sub _ e,sz,
    (p r u T).restrict (fun _ m=>v _ m)⟩


open Array101.Palette.Scale.Tile (Ledger Point)

theorem ledger (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d z:Nat) (rp:0≤R) (hd:0<d) (hz:0<z) :
    ∃N:Nat,0<N ∧ ∀M:Nat,∃l:List K,(∀x∈l,Algebraic K x) ∧
    ∀{B:Type} {table:Book V (Quad V) B} {s:List V} {t j:List (Quad V)}
      {X Y:V→K} {W:Quad V→K×K} {L:List B} {w:Quad V→Point} {f:V×V→Point}
      {a b:Quad V→V} {x y:Quad V→Nat} {host:Quad V→B} {C D size:Nat},
    Ready table s t X Y W R d z N M→(∀b,table.sh b⊆s)→
    Ledger table j s L a b x y host w f C D size→
    ∃q:List (Quad V),q.Sublist j ∧ q⊆t ∧ s.length*s.length<rate C*q.length ∧
      Regulated (·∈q) X l ∧ ∃Z:V→K,(∀p,Z p≠0) ∧ ∀e∈q,∀i j k,
      Ratio X (name i e) (name j e) (name k e)≠0→
      LocalUnit l (charge X Z (name i e) (name j e) (name k e)):=by
  obtain ⟨N,h,k⟩:=gather law cg bar cp R d z rp hd hz
  refine ⟨N,h,?_⟩
  intro M
  obtain ⟨l,w,p⟩:=k M
  refine ⟨l,w,?_⟩
  intro B table s t j X Y W L w₀ f a b x y host C D size r u o
  obtain ⟨J,lo,hi⟩:=Array101.Palette.Scale.tall o.c o.base s.length o.reach
  obtain ⟨q,m,sub,sz,h⟩:=p r u (o.orchard ⟨lo,hi⟩)
  exact ⟨_,m,sub,sz,h,_,h.scaled⟩

end Beacon
end
end Aperture101.Motion

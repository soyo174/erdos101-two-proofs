import ApertureBeamVacancy101
/- The terminal exclusion. A second positive-density cover is unnecessary. -/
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

def Second (V K:Type) [Field K] [LE K]:Prop:=
  ∀R:K,∀D:Nat,0≤R→0<D→∃R':K,∃d:Nat,0≤R' ∧ 0<d ∧
    ∀N₀:Nat,∃M N:Nat,∀{s:List V}{t:List (Quad V)}{X Y:V→K}{W:Quad V→K×K},
      Raw s t X Y W R→N≤s.length→s.length*s.length≤D*t.length→
      ∃s₁:List V,s₁⊆s ∧ ∃t₁:List (Quad V),t₁⊆t ∧ ∃Y₁:V→K,∃W₁:Quad V→K×K,
        N₀≤s₁.length ∧ s₁.length≤M ∧ Raw s₁ t₁ X Y₁ W₁ R' ∧
        Strong s₁ t₁ d ∧ Hull.Full t₁ X Y₁ W₁

theorem unpayable (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (r:Second V K)
    (R:K) (D:Nat) (rp:0≤R) (dp:0<D) (ar:ProperBox J):
    ∃N:Nat,∀{s:List V}{t:List (Quad V)}{X Y Z f:V→K}{W:Quad V→K×K},
      Raw s t X Y W R→N≤s.length→s.length*s.length≤D*t.length→¬Fund s t X Z f l:=by
  obtain ⟨R',d,r₁,d₁,k⟩:=r R (2*D) rp (by omega)
  obtain ⟨N₀,_,y⟩:=tickets law cg bar cp R' d r₁ d₁ ar
  obtain ⟨M,N,p⟩:=k N₀
  obtain ⟨r,h⟩:=y M
  obtain ⟨m,j⟩:=vacancy law r D dp
  refine ⟨m+1+N,?_⟩
  intro s t X Y Z f W v q g a
  obtain ⟨Z',x,u⟩:=h a
  obtain ⟨F,b,r₂,f₀,g₀⟩:=j v (by omega) g x
  obtain ⟨s₁,u₁,t₁,u₂,Y₁,W₁,o,w,j₁,k₁,m₁⟩:=p r₂ (by omega) f₀
  obtain ⟨e,i,h₀⟩:=u u₁ (u₂.trans b.subset) o w j₁ k₁ m₁
  exact g₀ _ (u₂ i) h₀


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unpack (r:Raw s t X Y W R) (j:t₁⊆t) (nd:t₁.Nodup):Raw s t₁ X Y W R:=
  ⟨⟨⟨r.gr.g.points,fun _ i=>r.gr.g.properE _ (j i),fun _ i=>r.gr.g.vertices _ (j i)⟩,
    fun _ i=>r.gr.col _ (j i),r.gr.nv,nd,
    fun _ i _ b=>r.gr.uq _ (j i) _ (j b),fun _ i _ b=>r.gr.apart _ (j i) _ (j b)⟩,
    r.th,fun _ i=>r.sh _ (j i),fun _ i _ b=>r.gp _ (j i) _ (j b),r.bx⟩

theorem exclusion (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (ar:Arithmetic K) (r:Second V K)
    (R:K) (d A H D:Nat) (rp:0≤R) (hd:0<d) :
    ∃N₀:Nat,0<N₀ ∧ ∀h:Nat,N₀≤h→∃N:Nat,
    ∀{B:Type} {table:Book V (Quad V) B} {s s₀:List V} {t t₀:List (Quad V)}
      {X Y X₀ Y₀:V→K} {W W₀:Quad V→K×K} {L:List B},
      Boards s₀ t₀ X₀ Y₀ W₀ table L s A H D h→(∀b:B,b∈L)→
      table.z=zeta (quota A H D)→N≤s.length→
      Raw s t X Y W R→
      (∀b,Raw (table.sh b) (table.rows b) X Y W R)→
      (∀b,Strong (table.sh b) (table.rows b) d)→
      (∀b,Hull.Full (table.rows b) X Y W)→(∀b,table.rows b⊆t)→
      (∀b,Echoes s t (table.sh b) (table.rows b) X)→False:=by
  obtain ⟨N₀,hn,h⟩:=harvest law cg bar cp R d A H D rp hd
  refine ⟨N₀,hn,?_⟩
  intro k hk
  let C:=quota A H D
  obtain ⟨l,p,u⟩:=h k hk
  obtain ⟨J,g⟩:=ar l p
  obtain ⟨N,m⟩:=unpayable law cg bar cp r R (rate C) rp (by unfold Array101.Palette.Scale.rate;omega) g
  refine ⟨N+stars C+C*C*k,?_⟩
  intro B table s s₀ t t₀ X Y X₀ Y₀ W W₀ L a o z b raw Y' strong f sub e
  obtain ⟨q,_,a₁,b₁,c,_,Z,g₀,k₀⟩:=u a o z (show stars C+C*C*k≤s.length by omega)
    Y' strong f sub e
  exact m (unpack raw a₁ b₁) (by omega) (Nat.le_of_lt c) k₀


def First (V K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]:Prop:=
  ∃R:K,∃d A H D:Nat,0≤R ∧ 0<d ∧ ∀N₀:Nat,∃h:Nat,N₀≤h ∧ ∀N:Nat,
    ∃B:Type,∃table:Book V (Quad V) B,∃s s₀:List V,∃t t₀:List (Quad V),
    ∃X Y X₀ Y₀:V→K,∃W W₀:Quad V→K×K,∃L:List B,
      Boards s₀ t₀ X₀ Y₀ W₀ table L s A H D h ∧ (∀b:B,b∈L) ∧
      table.z=zeta (quota A H D) ∧ N≤s.length ∧ Raw s t X Y W R ∧
      (∀b,Raw (table.sh b) (table.rows b) X Y W R) ∧
      (∀b,Strong (table.sh b) (table.rows b) d) ∧
      (∀b,Hull.Full (table.rows b) X Y W) ∧ (∀b,table.rows b⊆t) ∧
      (∀b,Echoes s t (table.sh b) (table.rows b) X)

theorem finish (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (ar:Arithmetic K) (r:Second V K):¬First V K:=by
  rintro ⟨R,d,A,H,D,rp,hd,f⟩
  obtain ⟨N₀,_,v⟩:=exclusion law cg bar cp ar r R d A H D rp hd
  obtain ⟨h,u,m⟩:=f N₀
  obtain ⟨N,p⟩:=v h u
  obtain ⟨B,table,s,s₀,t,t₀,X,Y,X₀,Y₀,W,W₀,L,a,o,z,b,raw,c,g,j,k,l⟩:=m N
  exact p a o z b raw c g j k l

end Beacon
end
end Aperture101.Motion

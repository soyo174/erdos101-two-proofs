import ApertureBeamSample101
/- Use the same indexed extraction twice without any uniformity assumption on the second strong constant. -/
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

theorem First.rich (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (a:First V K):
    ∃R:K,∃D:Nat,∃l:List K,0≤R ∧ 0<D ∧ (∀x∈l, Algebraic K x) ∧ Rich V R D l:=by
  obtain ⟨R,d,A,H,D,rp,hd,f⟩:=a
  obtain ⟨N₀,_,y⟩:=harvest law cg bar cp R d A H D rp hd
  obtain ⟨h,u,m⟩:=f N₀
  obtain ⟨l,p,v⟩:=y h u
  let C:=quota A H D
  refine ⟨R,rate C,l,rp,by unfold Array101.Palette.Scale.rate;omega,p,?_⟩
  intro N
  obtain ⟨B,table,s,s₀,t,t₀,X,Y,X₀,Y₀,W,W₀,L,c,o,z,b,raw,k,g,j,r,e⟩:=m (N+stars C+C*C*h)
  obtain ⟨q,_,a₁,b₁,a₂,_,Z,f₀,k₀⟩:=v c o z (show stars C+C*C*h≤s.length by omega)
    k g j r e
  exact ⟨s,q,X,Y,W,Z,f₀,by omega,unpack raw a₁ b₁,Nat.le_of_lt a₂,k₀⟩

theorem one (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (ar:Arithmetic K) (o:OpeningOne V K) (R:K) (D:Nat)
    (rp:0≤R) (dp:0<D) (h:Dense (V:=V) R D (fun _ _ _ _=>True)):False:=by
  obtain ⟨R',d,l,p,q,k,a⟩:=First.rich law cg bar cp (o R D rp dp _ h).first
  obtain ⟨J,w⟩:=ar l k
  obtain ⟨θ,b⟩:=thin_out law cg bar cp R' d p q w a
  exact no_batch (o R' (2*d) p (by omega) _ b)

end Beacon
end
end Aperture101.Motion

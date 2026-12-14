import ApertureBeamClock101
/- Tracking the source of a cover. An indexed sample plays no role in the arithmetic apart from the horizontal data and two inclusions. -/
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

abbrev Sample (V K:Type):=Nat→List V→List (Quad V)→(V→K)→Prop

def Dense (R:K) (D:Nat) (P:Sample V K):Prop:=
  ∀i:Nat,∃s:List V,∃t:List (Quad V),∃X Y:V→K,∃W:Quad V→K×K,
    i≤s.length ∧ Raw s t X Y W R ∧ s.length*s.length≤D*t.length ∧ P i s t X

def Batch (P:Sample V K):Prop:=
  ∃R:K,∃d A H D:Nat,0≤R ∧ 0<d ∧ ∀N₀:Nat,∃h:Nat,N₀≤h ∧ ∀N:Nat,
    ∃B:Type,∃table:Book V (Quad V) B,∃s s₀:List V,∃t t₀:List (Quad V),
    ∃X Y X₀ Y₀:V→K,∃W W₀:Quad V→K×K,∃L:List B,
      Boards s₀ t₀ X₀ Y₀ W₀ table L s A H D h ∧ (∀b:B,b∈L) ∧
      table.z=zeta (quota A H D) ∧ N≤s.length ∧ Raw s t X Y W R ∧
      (∀b,Raw (table.sh b) (table.rows b) X Y W R) ∧
      (∀b,Strong (table.sh b) (table.rows b) d) ∧
      (∀b,Hull.Full (table.rows b) X Y W) ∧ (∀b,table.rows b⊆t) ∧
      (∀b,Echoes s t (table.sh b) (table.rows b) X) ∧
      ∃i:Nat,N≤i ∧ ∃s':List V,∃t':List (Quad V), P i s' t' X ∧ s⊆s' ∧ t⊆t'

def OpeningOne (V K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]:Prop:=
  ∀R:K,∀D:Nat,0≤R→0<D→∀P:Sample V K,Dense R D P→Batch P

def Rich (V:Type) (R:K) (D:Nat) (l:List K):Prop:=
  ∀N:Nat,∃s:List V,∃t:List (Quad V),∃X Y:V→K,∃W:Quad V→K×K,∃Z f:V→K,
    N≤s.length ∧ Raw s t X Y W R ∧ s.length*s.length≤D*t.length ∧ Fund s t X Z f l

def NoWindows (θ:Nat→Nat):Sample V K:=fun k s t X=>
  ∀d:Nat,0<d→d≤k→∀{s₁:List V}{t₁:List (Quad V)}{Y:V→K}{W:Quad V→K×K}{R':K},
    s₁⊆s→t₁⊆t→θ d≤s₁.length→s₁.length≤k→
    Raw s₁ t₁ X Y W R'→Strong s₁ t₁ d→¬Hull.Full t₁ X Y W

theorem thin_out (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (rp:0≤R) (dp:0<D) (ar:ProperBox J)
    (rich:Rich V R D l):
    ∃θ:Nat→Nat,Dense R (2*D) (NoWindows (V:=V) θ):=by
  obtain ⟨L,g,C,_,q⟩:=ar.round
  obtain ⟨θ,books⟩:=clock law cg bar cp R C rp g
  refine ⟨θ,?_⟩
  intro k
  obtain ⟨r,b⟩:=books k
  obtain ⟨N,p⟩:=vacancy law r D dp
  obtain ⟨s,t,X,Y,W,Z,f,h,m,d,a⟩:=rich (N+1+k)
  obtain ⟨Z',a₀,h₀⟩:=a.reprice q
  obtain ⟨t',sub,v,ratio,none⟩:=p m (by omega) d a₀.cash.tagged.1
  refine ⟨s,t',X,Y,W,by omega,v,ratio,?_⟩
  intro d dp dx u F Y' W' R' su ft A B rg st full
  have raw:Raw u F X Y' W' R:=⟨rg.gr,rg.th,rg.sh,rg.gp,fun _ j=>m.bx _ (su j)⟩
  obtain ⟨e,i,j⟩:=b d dp dx a₀ h₀ su (ft.trans sub.subset) A B raw st full
  exact none _ (ft i) j



theorem Batch.first {P:Sample V K} (a:Batch P):First V K:=by
  obtain ⟨R,d,A,H,D,rp,hd,p⟩:=a
  refine ⟨R,d,A,H,D,rp,hd,?_⟩
  intro N₀
  obtain ⟨h,y,q⟩:=p N₀
  refine ⟨h,y,?_⟩
  intro N
  obtain ⟨B,table,s,s₀,t,t₀,X,Y,X₀,Y₀,W,W₀,L,c,o,z,b,raw,k,g,j,u,e,_⟩:=q N
  exact ⟨B,table,s,s₀,t,t₀,X,Y,X₀,Y₀,W,W₀,L,c,o,z,b,raw,k,g,j,u,e⟩


omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem no_batch:¬Batch (V:=V) (K:=K) (NoWindows θ):=by
  rintro ⟨R,d,A,H,D,rp,hd,p⟩
  obtain ⟨h,y,q⟩:=p (D*θ d+1)
  obtain ⟨B,table,s,s₀,t,t₀,X,Y,X₀,Y₀,W,W₀,L,c,o,z,b,raw,k,g,j,u,e,i,v,s',t',P,w,m⟩:=
    q (D*h+d+1)
  have ne:L≠[]:=by
    intro r
    have a:=c.ample
    rw [r,List.flatMap_nil,List.length_nil,Nat.mul_zero] at a
    have n:0<s.length:=by omega
    exact Nat.not_lt_of_ge a (Nat.mul_pos n n)
  obtain ⟨l,lh⟩:=L.exists_mem_of_ne_nil ne
  have lo:θ d≤(table.sh l).length:=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (show D*θ d ≤ h by omega) (c.sizes l lh).1) c.scale
  have hi:=(c.sizes l lh).2
  exact P d hd (by omega) ((c.active l lh).trans w) ((u l).trans m) lo (by omega)
    (k l) (g l) (j l)

end Beacon
end
end Aperture101.Motion

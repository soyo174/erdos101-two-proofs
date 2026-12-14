import ApertureBeaconAttain101
/- PaletteMajority supplies simultaneous agreement without a union bound over valuations or scalar tests. -/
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


theorem Native.mul (a:Native O x) (v:Place O) (b:Native O y) : Native O (x*y):=by
  have u:=a.1
  have w:=b.1
  have eq:(x*y)⁻¹=x⁻¹*y⁻¹:=by grind
  exact ⟨by grind,v.mul a.2.1 b.2.1,eq ▸ v.mul a.2.2 b.2.2⟩

theorem Native.flip (a:Native O x) : Native O x⁻¹:=by
  have u:=a.1
  have eq:(x⁻¹)⁻¹=x:=by grind
  exact ⟨by grind,a.2.2,by rw [eq];exact a.2.1⟩

theorem Place.one_native (v:Place O) : Native O 1 :=
  ⟨by grind,v.one,by rw [show (1:K)⁻¹=1 by grind]; exact v.one⟩

theorem units (a:Cheaper O x y) (b:Cheaper O y x) (d:y≠0) :
    ∃u:K,Native O u ∧ x=y*u:=by
  obtain ⟨r,q,e⟩:=a
  obtain ⟨s,h,w⟩:=b
  have j:r*s=1:=by grind
  have n:r≠0:=by grind
  have l:r⁻¹=s:=by grind
  exact ⟨r,⟨n,q,l ▸ h⟩,e⟩

structure Family (table:Book V (Quad V) B) (X:V→K) (A₀:B→V→K)
    (D:(V→K)→Prop) (l:List K) : Prop where
  sheet:∀b,Sheet (table.sh b) (table.rows b) X (A₀ b) D l table.z
  cover:∀b,Seen (table.sh b) (table.rows b)
  tagged:∀b,Tagged (table.rows b) X (A₀ b) (fun i=>i∈l)

theorem Family.compare (a:Family table X A₀ D l) (y:Tree table E)
    (v:Place O) (h:Good O l) (d:D f) (i j:E) :
    say O (table.sh (y.host i)) (A₀ (y.host i)) f =
    say O (table.sh (y.host j)) (A₀ (y.host j)) f:=by
  have r:Agree table (read O f) (fun b=>say O (table.sh b) (A₀ b) f):=
    fun b=>(a.sheet b).votes v h d
  exact y.simultaneous r i j

theorem Family.limits (a:Family table X A₀ D l) (y:Tree table E) (v:Place O) :
    ∃c:E→K,∀i,Limit O (table.sh (y.host i)) (A₀ (y.host i)) (c i):=by
  apply Classical.axiomOfChoice
  intro i
  apply some_limit v (a.sheet (y.host i)).nonzero
  intro m
  have n:=y.large i
  have z:=(y.init i).2.2
  have e:y.seed i=[]:=by
    cases g:y.seed i with
    | nil=>rfl
    | cons p l=>exact False.elim (List.not_mem_nil (m ▸ z (g ▸ List.mem_cons_self)))
  simp [e,m] at n

def Aligned (O:K→Prop) (y:Tree table E) (A₀:B→V→K)
    (w:V→K) (c:E→K) : Prop :=
  (∀i,c i≠0) ∧ (∀p,w p≠0) ∧ ∀i,∀p∈table.sh (y.host i),
    ∃u:K,Native O u ∧ w p=(A₀ (y.host i) p*(c i)⁻¹)*u

theorem Family.align (a:Family table X A₀ D l) (y:Tree table E)
    (v:Place O) (h:Good O l) : ∃w c,Aligned O y A₀ w c:=by
  obtain ⟨c,k⟩:=a.limits y v
  let R:=fun i p=>A₀ (y.host i) p*(c i)⁻¹
  have n:∀i p,R i p≠0:=by
    intro i p
    have r:=(k i).nz
    have z:=(a.sheet (y.host i)).nonzero p
    unfold R
    grind
  have compare:∀i j,∀p∈table.sh (y.host i),p∈table.sh (y.host j)→Cheaper O (R i p) (R j p):=by
    intro i j p m u
    exact (a.sheet _).compare v h (fun _ d=>a.compare y v h d j i) (k j) (k i) u m
  have make:∀p,∃u:K,u≠0 ∧ ∀i,p∈table.sh (y.host i)→∃r,Native O r ∧ u=R i p*r:=by
    intro p
    by_cases b:∃j,p∈table.sh (y.host j)
    · obtain ⟨j,m⟩:=b
      exact ⟨_,n j p,fun i u=>units (compare j i p m u) (compare i j p u m) (n i p)⟩
    exact ⟨1,by grind,fun i m=>False.elim (b ⟨i,m⟩)⟩
  obtain ⟨w,e⟩:=Classical.axiomOfChoice make
  exact ⟨w,c,(fun i=>(k i).nz),fun p=>(e p).1,fun i p m=>(e p).2 i m⟩

end Beacon
end
end Aperture101.Motion

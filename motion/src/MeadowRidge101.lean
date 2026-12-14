import MeadowJet101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


variable (C:Plate I J K b d)

def Plate.mass := glue C.yl C.den
def toll (b d r:Nat):Nat:=(r+1)*(d+b+1)

theorem Plate.mass_pos (p:Tile I J K) (m:C.Right p):C.mass p≠0:=
  (thread _).mpr (fun i _=>(m i).2.2)
theorem Plate.mass_crop:Crop C.all (toll b d C.yl.length) C.mass:=
  (stitch (fun j _=>C.den_crop j)).more (by unfold toll;rw [Nat.succ_mul];omega)


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


def Near (A:Ultra) (C:Plate I J K b d) (p:Tile I J K) (u:Nat→Tile I J K):Prop:=
  ∀x∈C.all,Follows A (fun n=>x (u n)) (x p)

theorem ridge (A:Ultra) (cp:Supremum K) (i:I) (a:Crop C.all n Z):
    ∃W,Crop C.all (n+toll b d C.yl.length) W ∧ ∀p,C.Right p→
      ∀s:Nat→K,Follows A s 0→A.p (fun n=>s n≠0)→
      ∃U:Nat→Tile I J K, Near A C p U ∧
        A.p (fun n=>∀j,C.eqn j (U n)=0) ∧
        (∀n,(U n).1=bump i p (s n*C.mass p)) ∧
        Turn A s (fun n=>Z (U n)) (Z p) (W p):=by
  obtain ⟨H,m⟩:=Classical.axiomOfChoice (fun j=>branch cp A C j i)
  let Y:=fun j p=>(0-H j p*(C.den j p)⁻¹)*C.mass p
  let X (j:I) (p:Tile I J K):=C.mass p*(if j=i then 1 else 0)
  let T (p:Tile I J K) (s:Nat→K) (u:Nat→Tile I J K):Prop:=
    C.Right p ∧ (∀j, Turn A s (fun n=>(u n).1 j) (p.1 j) (X j p)) ∧
      (∀j, Turn A s (fun n=>(u n).2 j) (p.2 j) (Y j p))
  have covers:∀x∈C.all,∃g,Crop C.all (toll b d C.yl.length) g ∧ Speed A T x g:=by
    intro x e
    rcases C.each e with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨f,g,r⟩:=tug (L:=C.yl) rfl (fun k _=>C.den_crop k) j (C.ye j)
      have h:=((Crop.const 0).sub (m j).1).prod g
      refine ⟨_,h.more (by unfold toll;rw [Nat.succ_mul];omega),?_⟩
      intro z s u l t
      have hy:Y j z=(0-H j z)*f z:=by
        have w:=Field.mul_inv_cancel (t.1 j).2.2
        unfold Y Plate.mass;rw [r];grind
      have q:=t.2.2 j; rw [hy] at q; exact q
    exact ⟨_,C.mass_crop.scale (if j=i then 1 else 0),fun _ _ _ _ t=>t.2.1 j⟩
  obtain ⟨W,z,w⟩:=a.drive covers (fun _ m=>m)
  refine ⟨W,z,?_⟩
  intro p r s l h
  let t:=fun n=>s n*C.mass p
  have z₀:Follows A t 0:=by
    have q:=l.prod (Follows.fixed A (C.mass p))
    rw [Semiring.zero_mul] at q;exact q
  have n₀:A.p (fun n=>t n≠0):=A.more h (fun n q=>by have := C.mass_pos p r;unfold t;grind)
  obtain ⟨v,k⟩:=Classical.axiomOfChoice (fun j=>(m j).2 p r t z₀ n₀)
  let U:=fun n=>(bump i p (t n),fun j=>v j n)
  have tx (j:I):Turn A s (fun n=>(U n).1 j) (p.1 j) (X j p):=by
    have t₀:=Turn.shift (p.1 j) s (Follows.fixed A (X j p))
    simp only [X,U,bump,t,Semiring.mul_assoc] at t₀ ⊢
    exact t₀
  have ty (j:J):Turn A s (fun n=>(U n).2 j) (p.2 j) (Y j p):=
    (k j).1.rescale (c:=C.mass p)
  refine ⟨U,?_,?_,fun _=>rfl,w p s U l ⟨r,tx,ty⟩⟩
  · intro q e
    rcases C.each e with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (ty j).limit l
    exact (tx j).limit l
  exact A.more (at_once A C.yl (fun j n=>C.eqn j (U n)=0) (fun j _=>(k j).2))
    fun _ g j=>g j (C.ye j)

end
end Array101.Meadow
#print axioms Array101.Meadow.ridge
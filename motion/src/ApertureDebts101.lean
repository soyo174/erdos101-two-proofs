import ApertureCollision101
/- Only pairs of distinct actual labels in the same role count. -/
namespace Aperture101.Burst
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K M : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m : Nat}
variable {R T : K}

variable {A N L : Nat} {G : Type} {aa bb cc : V→G} {l : List V}


def used (s : List V) (t : List (Quad V)) (role : Quad V→V) :=
  part s (fun i=>∃e∈t,role e=i)

def clashes (l : List V) (name : V→G) :=
  l.flatMap fun i=>(part l (fun j=>name i=name j ∧ i≠j)).map (Prod.mk i)

def debts (s : List V) (t : List (Quad V)) (a b c : V→G) :=
  clashes (used s t Quad.a) a ++ clashes (used s t Quad.b) b ++ clashes (used s t Quad.c) c

theorem owing {role : Quad V→V} {name : V→G} (is : i∈s) (js : j∈s)
    (et : e∈t) (ft : f∈t) (ei : role e=i) (fj : role f=j)
    (match' : name i=name j) (ne : i≠j) :
    (i,j)∈clashes (used s t role) name := by
  have a : i∈used s t role := mem.mpr ⟨is,e,et,ei⟩
  have b : j∈used s t role := mem.mpr ⟨js,f,ft,fj⟩
  exact List.mem_flatMap.mpr ⟨i,a,List.mem_map.mpr ⟨j,mem.mpr ⟨b,match',ne⟩,rfl⟩⟩

theorem debt_length (l : List V) (name : V→G) :
    (clashes l name).length =
      mass l (fun i=>(part l (fun j=>name i=name j ∧ i≠j)).length) := by
  simp only [clashes,List.length_flatMap,List.length_map,CapAD101.mass]

theorem clashes_le {name : V→G} {B : Nat}
    (rate : ∀i∈l,(part l (fun j=>name j=name i)).length≤B) :
    (clashes l name).length ≤ l.length*B := by
  rw [debt_length,←mass_const l]
  apply mass_mono
  intro i hi
  refine Nat.le_trans ?_ (rate i hi)
  rw [←Harvest.mtick,←Harvest.mtick]
  apply mass_mono
  intro j _
  unfold tick;split <;> split <;> grind

def Sparse (s : List V) (t : List (Quad V)) (role : Quad V→V) (name : V→G) (B : Nat) : Prop :=
  ∀i∈used s t role,(part (used s t role) (fun j=>name j=name i)).length≤B

theorem Sparse.bound {role : Quad V→V} {name : V→G} {B : Nat}
    (h : Sparse s t role name B) : (clashes (used s t role) name).length ≤ s.length*B :=
  Nat.le_trans (clashes_le h) (Nat.mul_le_mul_right _
    (List.Sublist.length_le (show (used s t role).Sublist s from List.filter_sublist)))

theorem debts_le {B : Nat} (a : Sparse s t Quad.a aa B) (b : Sparse s t Quad.b bb B)
    (c : Sparse s t Quad.c cc B) : (debts s t aa bb cc).length≤3*(s.length*B) := by
  have := a.bound; have := b.bound; have := c.bound
  unfold debts;rw [List.length_append,List.length_append]
  omega

theorem outside_dist {e f : Quad V} (nd : s.Nodup)
    (out : ∀ i∈s, i∉l→∀g∈P,∀h∈P,y i≤Radar.val Z g (x i)→y i<Radar.val Z h (x i))
    (ep : e∈P) (fp : f∈P) : Radar.dist s x y Z e f ≤ l.length := by
  apply (cell nd).length_le_of_subset
  intro i hi
  apply Classical.byContradiction
  intro n
  obtain ⟨is,d⟩ := mem.mp hi
  have a := out _ is n _ ep _ fp
  have b := out _ is n _ fp _ ep
  unfold Radar.meets at d;grind

end
end Aperture101.Burst

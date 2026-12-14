import ApertureTransfer101
/- A canonical pair of bounded alphabets; no fixed ambient label type is used in the bound. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E]


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : V→K} {Z : Quad V→K×K}
    {j : V→I} {r : I→V} {e : Quad V} {a : V}


def no (s : List V) (i:V) := s.idxOf i
def readAt (v:V) (s : List V) (n : Nat) := s[n]?.getD v

theorem back (v:V) (s : List V) : Back s (no s) (readAt v s) := by
  intro i hi
  have m := List.idxOf_lt_length_of_mem hi
  unfold no readAt
  rw [List.getElem?_eq_getElem m,List.getElem_idxOf m]
  rfl

def palette (l : List Nat) :=
  ((pairs (pairs l l) (pairs l l))).map (fun z=> (⟨z.1.1,z.1.2,z.2.1,z.2.2⟩:Quad Nat))

theorem freeze (g : FrameGraph s t (point x y)) {m:Nat} (b : s.length≤m) :
    s.map (no s)∈tuples (List.range m) m ∧
    t.map (rowMap (no s))∈tuples (palette (List.range m)) (m*m) := by
  have entry (i:V) (d:i∈s) : no s i∈List.range m :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem d) b)
  have lim : t.length ≤ m*m := by
    let f := fun e:Quad V=>(e.a,e.b)
    have nd : (t.map f).Nodup := by
      apply injective_map101 g.nd
      intro e he k hk w
      exact g.uq _ he _ hk _ (by exact List.mem_cons_self (a:=f e))
        (show f e∈CapAD101.edges k from w.symm ▸ (by simp [f,CapAD101.edges]))
    have sub : t.map f ⊆ pairs s s := by
      intro p hp
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hp
      obtain ⟨i,j,_⟩ := g.g.vertices _ m
      exact pair_in i j
    have len (l : List V) : (pairs l s).length=l.length*s.length := by
      induction l with
      | nil => simp [pairs]
      | cons i l ih =>
        simp only [pairs,List.flatMap_cons,List.length_append,List.length_map] at *
        rw [List.length_cons,Nat.add_mul, Nat.one_mul,ih,Nat.add_comm]
    have h := nd.length_le_of_subset sub
    rw [List.length_map,len] at h
    exact Nat.le_trans h (Nat.mul_le_mul b b)
  constructor
  · apply all_tuples _ (by simpa using b)
    intro i hi
    obtain ⟨o,d,rfl⟩ := List.mem_map.mp hi
    exact entry _ d
  apply all_tuples _ (by simpa using lim)
  intro e he
  obtain ⟨o,d,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,b,c,d⟩ := g.g.vertices _ d
  exact List.mem_map_of_mem (pair_in (pair_in (entry _ a) (entry _ b))
    (pair_in (entry _ c) (entry _ d)))

theorem renamed_book (b : Back s j r) (g : FrameGraph s t (point x y)) :
    Horizon.book (s.map j) (t.map (rowMap j)) (x ∘ r) (y ∘ r) (Z ∘ rowMap r) =
    Horizon.book s t x y Z := by
  simp only [Horizon.book,Trace.controls,List.map_map]
  have m (i) (h:i∈s) := b _ h
  have u (e) (h:e∈t) := rowBack b g h
  congr 2
  · exact List.map_congr_left (fun i h=>congrArg x (m i h))
  · exact List.map_congr_left (fun i h=>congrArg y (m i h))
  · exact List.map_congr_left (fun e h=>congrArg (fun f=>(Z f).1) (u e h))
  · exact List.map_congr_left (fun e h=>congrArg (fun f=>(Z f).2) (u e h))


end
end Aperture101.Germ

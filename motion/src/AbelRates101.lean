import AbelCharge101
namespace Array101.Abel.Chase
open Lean.Grind Classical Aperture101
open Lean.Grind.IntModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
open Array101.Abel.Monochrome
open Array101.Abel.Lattice (Vector Slot unit row eval eval_sub eval_add eval_scaled eval_zero eval_unit)
noncomputable section
set_option maxHeartbeats 1100000
variable {E V G : Type} [IntModule G] {s : List V} {t : List E} {r : Row V E}
  {a b c : V → G} {x y z : Vector V}
variable {i : Fin 3} {u v w : V} {m n : Nat} {L : Nat → Nat} {p : Nat → G → Prop}

theorem uniformBound {I : Type} (s : List I) (p : I → Nat → Prop)
    (grow : ∀ i m n, m ≤ n → p i m → p i n)
    (ok : ∀ i ∈ s, ∃ n, p i n) : ∃ M : Nat, ∀ i ∈ s, p i M := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨m,hm⟩ := ok i (by simp)
    obtain ⟨n,hn⟩ := ih (fun j h => ok j (.tail _ h))
    refine ⟨m+n,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with eq|h
    · subst j; exact grow _ _ _ (by omega) hm
    exact grow _ _ _ (by omega) (hn _ h)

abbrev Panel := (Nat × Nat) × (Nat × Nat)
def labels : Row Nat Panel := ⟨fun p => p.1.1,fun p => p.1.2,fun p => p.2.1,fun p => p.2.2⟩

def Summand := Lattice.Form × Fin 3 × Nat × Nat

def settle (L : Nat → Nat) (h : Nat) (z : Summand) (N : Nat) :=
  Ground labels (List.range h) z.1.2 →
  name z.1.2 labels z.2.1 z.2.2.1 = name z.1.2 labels z.2.1 z.2.2.2 →
  Near z.1.2 labels L z.2.1 z.2.2.1 z.2.2.2 N

theorem rates (h : Nat) (L : Nat → Nat) :
    ∃ M, ∀ z ∈ box (faces h) (box ([0,1,2] : List (Fin 3)) (box (List.range h) (List.range h))),
      settle L h z M := by
  apply uniformBound _ (settle L h)
  · intro i m n hm hp g eq
    exact Near.grow (@hp g eq) hm
  intro z hz
  obtain ⟨_,hz⟩ := mem_box.mp hz
  obtain ⟨_,hz⟩ := mem_box.mp hz
  obtain ⟨a,b⟩ := mem_box.mp hz
  by_cases g : Ground labels (List.range h) z.1.2
  · by_cases eq : name z.1.2 labels z.2.1 z.2.2.1 = name z.1.2 labels z.2.1 z.2.2.2
    · obtain ⟨N,k⟩ := charge (i:=z.2.1) L List.nodup_range g a b (iff_span.mp eq)
      exact ⟨N,fun _ _ => k⟩
    exact ⟨0,fun _ q => False.elim (eq q)⟩
  exact ⟨0,fun q => False.elim (g q)⟩

def archive (s : List V) (t : List E) (r : Row V E) := t.map (stamp r s)

theorem relocate (g : Ground r s t) (hu : u ∈ s) (hv : v ∈ s)
    (step : Near (archive s t r) labels L i (s.idxOf u) (s.idxOf v) n) :
    Near t r L i u v n := by
  intro G inst a b c p ok
  let f : Nat → V := fun j => (s[j]?).getD u
  have ft (w : V) (hw : w ∈ s) : f (s.idxOf w) = w := by
    have h := List.idxOf_lt_length_of_mem hw
    simp only [f,List.getElem?_eq_getElem h,List.getElem_idxOf h,Option.getD_some]
  have go : Rules (archive s t r) labels L (a ∘ f) (b ∘ f) (c ∘ f) p := by
    refine ⟨ok.clean,ok.grow,ok.combine,ok.scale,?_,?_⟩
    · intro j hj
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
      obtain ⟨A,B,C,_⟩ := g _ he
      simp only [labels,stamp,Function.comp_apply,ft _ A,ft _ B,ft _ C]
      exact ok.row _ he
    intro j hj k hk d
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
    obtain ⟨A,_,C,D⟩ := g _ he
    obtain ⟨a',_,c',d'⟩ := g _ hz
    simp only [labels,stamp,Function.comp_apply,ft _ A,ft _ C,ft _ a',ft _ c']
    exact ok.side _ he _ hz (rank_unique D d' d)
  have h := step _ _ _ _ go
  simpa only [atRole,Function.comp_apply,ft _ hu,ft _ hv] using h

def indexCode (s : List V) (t : List E) (r : Row V E) (i : Fin 3) (v : V) :=
  name (archive s t r) labels i (s.idxOf v)

theorem legal (s : List V) (r : Row V E) {e : E} (he : e ∈ t) :
    indexCode s t r 0 (r.A e) + indexCode s t r 1 (r.B e) = indexCode s t r 2 (r.C e) :=
  relation labels (t:=archive s t r) (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem out {e f : E} (he : e ∈ t) (hf : f ∈ t)
    (c : indexCode s t r 2 (r.C e) = indexCode s t r 2 (r.C f)) (d : r.D e = r.D f) :
    indexCode s t r 0 (r.A e) = indexCode s t r 0 (r.A f) :=
  cancel (t:=archive s t r) (r:=labels) (List.mem_map.mpr ⟨e,he,rfl⟩)
    (List.mem_map.mpr ⟨f,hf,rfl⟩) c (congrArg (fun x => s.idxOf x) d)

theorem universal (h : Nat) (L : Nat → Nat) : ∃ M : Nat,
    ∀ {V E : Type} {s : List V} {t : List E} {r : Row V E}, s.length ≤ h →
    t.length ≤ h^2 → Ground r s t →
    ∀ (i : Fin 3) (u v : V), u ∈ s → v ∈ s →
    indexCode s t r i u = indexCode s t r i v → Near t r L i u v M := by
  obtain ⟨M,hM⟩ := rates h L
  refine ⟨M,?_⟩
  intro V E s t r len cap g i u v hu hv eq
  have inside (u : V) (hu : u ∈ s) : s.idxOf u ∈ List.range h :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hu) len)
  have valid : Ground labels (List.range h) (archive s t r) := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    obtain ⟨A,B,C,D⟩ := g _ he
    exact ⟨inside _ A,inside _ B,inside _ C,inside _ D⟩
  have ok : ∀ j : Fin 3, j ∈ ([0,1,2] : List (Fin 3)) := by decide
  apply relocate g hu hv
  exact @hM (face r s t,i,s.idxOf u,s.idxOf v)
    (mem_box.mpr ⟨face_list len cap g,mem_box.mpr ⟨ok i,
      mem_box.mpr ⟨inside _ hu,inside _ hv⟩⟩⟩) valid eq

end
end Array101.Abel.Chase
#print axioms Array101.Abel.Chase.universal
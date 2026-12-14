import ApertureComb101
import ApertureAnchor101
namespace Aperture101.Cofactor
open Lean.Grind Classical Variation
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I J K A V : Type} [Field K]

open CapVal101 CapViewAD101
open CapAD101 (Quad)
variable {s F : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}

def columns : List V → List (V×Bool)
| [] => []
| i::s => (i,false)::(i,true)::columns s

theorem column_mem (j : V×Bool) : j ∈ columns s ↔ j.1 ∈ s := by
  rcases j with ⟨i,b⟩
  induction s with
  | nil => simp [columns]
  | cons u s h => cases b <;> simp [columns,h]

theorem column_nd (hs : s.Nodup) : (columns s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons i s ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hs
    simp [columns,column_mem,no,ih nd]

theorem column_len (s : List V) : (columns s).length=2*s.length := by
  induction s with
  | nil => simp [columns]
  | cons i s h => simp only [columns,List.length_cons,h];omega

def pair (c : V×Bool→K) (i : V) : K×K := (c (i,false),c (i,true))

def coord (x : K×K) (b : Bool) := if b then x.2 else x.1

def slopeRow (t : List (Quad V)) (F : List V) (x : V → K) (Z : Quad V → K×K)
    (j : V × Bool) : Quad V ⊕ (V×Bool) → K
| .inl e => if e ∈ pencil t j.1 then coord (normal x Z j.1 e) j.2 else 0
| .inr p => if p.1 ∈ F ∧ j=p then 1 else 0

theorem equation (s : List V) (c : V×Bool → K) (e : Quad V) :
    (tot (columns s) fun j => c j*slopeRow t F x Z j (.inl e)) =
      (tot (ends s (pencil t) e) fun i => dot (normal x Z i e) (pair c i)) := by
  rw [ends,part_sum]
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [columns,tc,ih]
    by_cases he : e ∈ pencil t i
    · simp only [slopeRow,he,if_pos,coord,dot,pair];grind
    · simp only [slopeRow,if_neg he];grind

theorem anchoring (nd : s.Nodup) (c : V×Bool → K) (p : V×Bool) :
    (tot (columns s) fun j => c j*slopeRow t F x Z j (.inr p)) =
      if p.1 ∈ s ∧ p.1 ∈ F then c p else 0 := by
  let d (j : V×Bool) := if p.1 ∈ F then c j else 0
  rw [show (tot (columns s) fun j => c j*slopeRow t F x Z j (.inr p)) =
      (tot (columns s) fun j => @ite K (j=p) (Classical.propDecidable _) (d j) 0) by
        apply same;intro j hj
        simp only [slopeRow,d]
        grind]
  erw [diagonal (column_nd nd) d p]
  have := column_mem (s:=s) p
  unfold d;grind

theorem test (nd : s.Nodup) (sub : F ⊆ s) (c : V×Bool → K) :
    (∀ u, (tot (columns s) fun j => c j*slopeRow t F x Z j u) = 0) ↔
    Motion s (pencil t) (normal x Z) (pair c) ∧ Fix F (pair c) := by
  constructor
  · intro h
    refine ⟨fun e => by rw [← equation (F:=F),h],?_⟩
    intro i hi
    have key (b : Bool) : c (i,b)=0 := by
      have k := h (.inr (i,b))
      rw [anchoring nd,if_pos ⟨sub hi,hi⟩] at k
      exact k
    unfold pair;rw [key,key]
  · rintro ⟨m,f⟩ (e|j)
    · rw [equation,m]
    · rw [anchoring nd]
      split
      · rename_i h
        rcases j with ⟨i,b⟩
        have k := f i h.2
        cases b
        · exact congrArg Prod.fst k
        · exact congrArg Prod.snd k
      · rfl

theorem matrix (nd : s.Nodup) (sub : F ⊆ s) (fix : Pins s (pencil t) (normal x Z) F) :
    Resolves (columns s) (slopeRow t F x Z) := by
  intro c h j m
  obtain ⟨p,f⟩ := (test nd sub c).mp h
  have k := fix _ p f j.1 ((column_mem j).mp m)
  rcases j with ⟨i,b⟩
  cases b
  · exact congrArg Prod.fst k
  · exact congrArg Prod.snd k


variable {x' y' : V → K} {Z' : Quad V → K×K}

theorem secant (g : FrameGraph s t (point x' y'))
    (sh : Net.Shines t x y Z) (sh' : Net.Shines t x' y' Z')
    (sub : F ⊆ s) (fix : ∀ i∈F, x' i=x i ∧ y' i=y i)
    (ne : ∃ i∈s, x' i≠x i ∨ y' i≠y i) :
    ∃ c : V×Bool→K, (∀ u, (tot (columns s) fun j => c j*slopeRow t F x' Z j u) = 0)
      ∧ ∃ j∈columns s, c j≠0 := by
  let c : V×Bool→K := fun j => coord (x' j.1 - x j.1,y' j.1 - y j.1) j.2
  refine ⟨c,(test g.nv sub _).mpr ⟨Tangent.motion g ?_,?_⟩,?_⟩
  · intro e he
    refine ⟨(Z' e).1-(Z e).1,(Z' e).2-(Z e).2,?_⟩
    intro i hi
    simp [pair,c,coord,sh' e he i hi,sh e he i hi]
    grind
  · intro i hi
    obtain ⟨u,v⟩ := fix i hi
    apply Prod.ext <;> simp [pair,c,coord,u,v] <;> grind
  · obtain ⟨i,hi,ne⟩ := ne
    rcases ne with nx|ny
    · exact ⟨(i,false),(column_mem _).mpr hi,by simp [c,coord];grind⟩
    · exact ⟨(i,true),(column_mem _).mpr hi,by simp [c,coord];grind⟩

def forms (s : List V) (X : A → V → K) : List (A → K) :=
  (fun _ => 1)::s.map (fun i b => X b i)

theorem form_lin (g : FrameGraph s t (point x y)) (X : A → V → K) (j : V×Bool)
    (r : Quad V ⊕ (V × Bool)) :
    Linear (forms s X) (fun b => slopeRow t F (X b) Z j r) := by
  rcases r with e|d
  · by_cases he : e ∈ pencil t j.1
    · simp only [slopeRow,if_pos he]
      have one (i : V) (hi : attends e i) : Linear (forms s X) (fun b => X b i) :=
        .atom _ (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,incident_mem g (Net.mem.mp he).1 hi,rfl⟩)))
      have a := one e.a (by simp [attends])
      have b := one e.b (by simp [attends])
      have c := one e.c (by simp [attends])
      have d := one e.d (by simp [attends])
      have w : Linear (forms s X) (fun b => weight (X b) j.1 e) := by
        by_cases ha : j.1=e.a
        · simp only [weight,if_pos ha];exact c.sub b
        by_cases hb : j.1=e.b
        · simp only [weight,if_neg ha,if_pos hb];exact a.sub d
        by_cases hc : j.1=e.c
        · simp only [weight,if_neg ha,if_neg hb,if_pos hc];exact d.sub a
        · simp only [weight,if_neg ha,if_neg hb,if_neg hc];exact b.sub c
      by_cases q : j.2=true
      · simp only [coord,if_pos q];exact w
      · simp only [coord,if_neg q];exact w.mul _
    · simp only [slopeRow,if_neg he];exact .zero
  · simp only [slopeRow]
    by_cases hd : d.1∈F ∧ j=d
    · simp only [if_pos hd];exact .atom _ (by simp [forms])
    · simp only [if_neg hd];exact .zero


/-- Global finiteness by a secant determinant. The hypotheses impose no
normalizations on slopes or affine data except matching on the anchor list.
The finite list may include nongeneric accidental incidences. -/
theorem embeddings {X Y : A → V → K} {Z : A → Quad V → K×K} {l : List A}
    (nd : l.Nodup) (sub : F ⊆ s)
    (gr : ∀ a∈l, FrameGraph s t (point (X a) (Y a)))
    (sh : ∀ a∈l, Net.Shines t (X a) (Y a) (Z a))
    (pi : ∀ a∈l, Pins s (pencil t) (normal (X a) (Z a)) F)
    (fix : ∀ a∈l, ∀ b∈l, ∀ i∈F, X b i=X a i ∧ Y b i=Y a i)
    (ne : ∀ a∈l, ∀ b∈l, b≠a → ∃ i∈s, X b i≠X a i ∨ Y b i≠Y a i) :
    l.length ≤ (s.length+1)^(2*s.length) := by
  by_cases ex : ∃ a, a∈l
  · obtain ⟨a,ha⟩ := ex
    let G := fun a b => slopeRow t F (X b) (Z a)
    have h := interpolate (g:=G) (s:=forms s X) (column_nd (gr a ha).nv) nd
      (fun i hi j _ => form_lin (gr i hi) X j)
      (fun i hi => matrix (gr i hi).nv sub (pi i hi))
      (fun i hi b hb bn => secant (gr b hb) (sh i hi) (sh b hb) sub
        (fix i hi b hb) (ne i hi b hb bn))
    simpa only [column_len,forms,List.length_cons,List.length_map] using h
  · cases l with
    | nil => exact Nat.zero_le _
    | cons a l => exact (ex ⟨a,by simp⟩).elim

end
end Aperture101.Cofactor

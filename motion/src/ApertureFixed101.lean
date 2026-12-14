import ApertureLimit101
/- Finite-pattern cofinal extraction and hereditary recentering, with all density and
regularity assumptions visible. -/
namespace Aperture101
open Lean.Grind Classical
attribute [local instance] Ring.intCast Semiring.natCast
universe u v w
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 700000

variable {V : Type v} {E : Type w} {r : Row V E} {s u : List V} {t v : List E} {R : K}

theorem cofinal (T : List E) (p : E → K → Prop)
    (mon : ∀ i ∈ T, ∀ δ ε, 0 < δ → δ ≤ ε → p i δ → p i ε)
    (h : ∀ ε, 0 < ε → ∃ i ∈ T, p i ε) :
    ∃ i ∈ T, ∀ ε, 0 < ε → p i ε := by
  induction T with
  | nil => obtain ⟨i,hi,_⟩ := h 1 OrderedRing.zero_lt_one; simp at hi
  | cons j T ih =>
    by_cases hit : ∀ ε, 0 < ε → p j ε
    · exact ⟨j,by simp,hit⟩
    · have fail : ∃ ε, 0 < ε ∧ ¬p j ε := by
        apply Classical.byContradiction
        intro he
        exact hit (fun ε hp => Classical.byContradiction (fun hf => he ⟨ε,hp,hf⟩))
      obtain ⟨ε,ep,hn⟩ := fail
      have ht (δ : K) (dp : 0 < δ) : ∃ i ∈ T, p i δ := by
        obtain ⟨z,zp,ze,zd⟩ := small ep dp
        obtain ⟨i,m,w⟩ := h z zp
        refine ⟨i,?_,mon i m _ _ zp zd w⟩
        rcases List.mem_cons.mp m with eq|hi
        · subst i; exact (hn (mon j (by simp) _ _ zp ze w)).elim
        · exact hi
      obtain ⟨i,hi,ok⟩ := ih (fun i hi => mon i (by simp [hi])) ht
      exact ⟨i,by simp [hi],ok⟩

def Narrow (r : Row V E) (s : List V) (t : List E) (R ε : K) :=
  ∃ x y : V → K, Gap r t x ∧ (∀ i ∈ s, Box R (x i)) ∧
    (∀ u : List V, u.Nodup → u ⊆ s → 5 ≤ u.length → Spread u x y) ∧
    Flat r t x y ∧ ∀ e ∈ t, ∀ f ∈ t, Box ε (ratio r x e - ratio r x f)

theorem Narrow.mono {ε δ : K} (h : Narrow r s t R ε) (h' : ε ≤ δ) : Narrow r s t R δ := by
  obtain ⟨x,y,g,b,p,f,q⟩ := h
  exact ⟨x,y,g,b,p,f,fun e he i hi => (q e he i hi).widen h'⟩

def Hereditary (r : Row V E) (s : List V) (t : List E) (K : Type u)
    [Field K] [LE K] : Prop :=
  ∀ (u : List V) (v : List E), u.Nodup → u ⊆ s → v ⊆ t → 5 ≤ u.length → Ground r u v →
    ∀ o ∈ v, CodeSheet r u v K

theorem heredity (cp : Supremum K) (hp : 0 < R)
    (ok : ∀ ε : K, 0 < ε → Narrow r s t R ε) : Hereditary r s t K := by
  intro u v un us vt hu gr o ho
  refine limit (r:=r) cp gr ?_ ho hp
  intro ε ep
  obtain ⟨x,y,g,b,p,f,q⟩ := ok ε ep
  exact ⟨x,y,fun e he i hi => g _ (vt he) _ (vt hi),fun i hi => b _ (us hi),
    p u un us hu,fun e he => f _ (vt he),fun e he i hi => q _ (vt he) _ (vt hi)⟩

theorem fixed {A : Type} (cp : Supremum K) (hp : 0 < R) (T : List A)
    (vertices : A → List V) (edges : A → List E) (keep : A → Prop)
    (supply : ∀ ε : K, 0 < ε → ∃ i ∈ T, keep i ∧ Narrow r (vertices i) (edges i) R ε) :
    ∃ i ∈ T, keep i ∧ Hereditary r (vertices i) (edges i) K := by
  obtain ⟨i,hi,p⟩ := cofinal T (fun i ε => keep i ∧ Narrow r (vertices i) (edges i) R ε)
    (fun _ _ _ _ _ u h => ⟨h.1,h.2.mono u⟩) supply
  exact ⟨i,hi,(p 1 OrderedRing.zero_lt_one).1,heredity cp hp (fun ε ep => (p _ ep).2)⟩

end Aperture101

import EscapeFamily101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def s : Pt := (1,0)
def t : Pt := (0,1)
def dir (x : ℝ) : Pt := (1,-x)
def lvl (x : ℝ) (v : Pt) : ℝ := v.1*x+v.2

theorem frame (v : Pt) : v = v.1 • s + v.2 • t := by ext <;> simp [s,t]

theorem expand (P : Pt →L[ℝ] E) (v : Pt) : P v = v.1 • P s + v.2 • P t := by
  exact (congrArg P (frame v)).trans (by rw [map_add,map_smul,map_smul])

theorem by_frame {P Q : Pt →L[ℝ] E} (hs : P s = Q s) (ht : P t = Q t) : P = Q := by
  exact ContinuousLinearMap.ext fun u => by rw [expand P u,expand Q u,hs,ht]

theorem dir_eq (P : Pt →L[ℝ] E) (x : ℝ) : P (dir x) = P s - x • P t := by
  rw [expand]; simp [dir,sub_eq_add_neg]


def basic (P : Pt →L[ℝ] E) (inj : Function.Injective P) : Model E where
  L := Submodule.span ℝ {P}
  H := 0
  symm := fun _ _ => rfl
  maps := fun _ => Submodule.zero_mem _
  rank := Or.inl rfl
  rigid B h m := by
    obtain ⟨u,hu⟩ := Submodule.mem_span_singleton.mp (m s)
    obtain ⟨v,hv⟩ := Submodule.mem_span_singleton.mp (m t)
    have e : u • t = v • s := inj (by
      rw [map_smul,map_smul]
      exact (DFunLike.congr_fun hu t).trans ((h s t).trans (DFunLike.congr_fun hv s).symm))
    have z : u = 0 := by simpa [s,t] using congrArg Prod.snd e
    have w : v = 0 := by simpa [s,t] using (congrArg Prod.fst e).symm
    refine ⟨0,by_frame ?_ ?_⟩
    · rw [←hu,z]; exact (zero_smul ℝ P).trans (zero_smul ℝ (0:Pt →L[ℝ] E)).symm
    · rw [←hv,w]; exact (zero_smul ℝ P).trans (zero_smul ℝ (0:Pt →L[ℝ] E)).symm

def quad (P : Pt →L[ℝ] D) (A : D →L[ℝ] Pt →L[ℝ] E)
    (ip : Function.Injective P) (ia : Function.Injective A)
    (sym : ∀ u v, A (P u) v = A (P v) u)
    (core : ∀ d e, A d t = A e s → ∃ c : ℝ, d = c • P s ∧ e = c • P t) :
    Model E where
  L := LinearMap.range A.toLinearMap
  H := A.comp P
  symm := sym
  maps x := ⟨_,rfl⟩
  rank := Or.inr (ia.comp ip)
  rigid B h m := by
    obtain ⟨u,hu⟩ := m s
    obtain ⟨v,hv⟩ := m t
    obtain ⟨c,hc,kc⟩ := core u v
      ((DFunLike.congr_fun hu t).trans ((h s t).trans (DFunLike.congr_fun hv s).symm))
    refine ⟨c,by_frame ?_ ?_⟩
    · rw [←hu,hc,map_smul]; rfl
    · rw [←hv,kc,map_smul]; rfl
end Mom101.Escape.Jet

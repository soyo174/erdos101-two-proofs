import EntryGate101
/-! The labels of the source and of its lines need not carry algebra.
Finite relabeling commutes with all raw conditions, including the cap. -/
namespace Entry101
open Lean.Grind Classical CapSupply101 CapPlane101
open Aperture101.Net (Inputs)
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 600000
variable {V E K A B : Type} [Field K]

private theorem transport (o : Original V E K)
    (f : V → A) (g : A → V) (hf : ∀ v ∈ o.s, g (f v) = v)
    (u : E → B) (w : B → E) (hu : ∀ e ∈ o.lines, w (u e) = e) :
    ∃ r : Original A B K, r.s.length = o.s.length ∧ r.lines.length = o.lines.length := by
  refine ⟨⟨o.s.map f, o.lines.map u, o.L ∘ w, o.x ∘ g, o.y ∘ g, ?_⟩,
    List.length_map f,List.length_map u⟩
  refine ⟨List.pairwise_map.mpr (o.raw.vertices.imp_of_mem
    (fun {a b} ha hb ne h => ne ((hf a ha).symm.trans ((congrArg g h).trans (hf b hb))))),
    ?_,?_,List.pairwise_map.mpr (o.raw.ids.imp_of_mem
    (fun {a b} ha hb ne h => ne ((hu a ha).symm.trans ((congrArg w h).trans (hu b hb))))),?_,?_⟩
  · intro a ha b hb x y
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    simp only [Function.comp_apply,hf c hc,hf d hd] at x y
    exact congrArg f (o.raw.distinct _ hc _ hd x y)
  · intro l s h k
    have sub := s.map g
    have eq : (o.s.map f).map g = o.s := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) hf).trans (by simp)
    rw [eq] at sub
    apply o.raw.cap (l.map g) sub (by rw [List.length_map,h])
    obtain ⟨x,y,a,b,line⟩ := k
    refine ⟨x,y,a,b,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact line i hi
  · intro a ha b hb eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    simp only [Function.comp_apply,hu c hc,hu d hd] at eq
    exact congrArg u (o.raw.lines _ hc _ hd eq)
  intro b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  rw [Function.comp_apply,hu e he,←o.raw.four e he]
  unfold lineHits
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_iff,ParamLine.atPoint,hf v hv]
  exact decide_eq_true_iff.symm

private theorem encode (l : List V) (v : V) (r : Nat → B)
    (ri : ∀ a b, r a = r b → a=b) :
    ∃ f : V → B, ∃ g : B → V, ∀ a ∈ l, g (f a) = a := by
  let g := fun b => if h : ∃ n, r n=b then l.getD (choose h) v else v
  refine ⟨fun a => r (l.idxOf a),g,?_⟩
  intro a ha
  have e : ∃ n, r n = r (l.idxOf a) := ⟨_,rfl⟩
  have hi := List.idxOf_lt_length_iff.mpr ha
  unfold g
  rw [dif_pos e,ri _ _ (choose_spec e),List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
  rfl

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Uniform reduction, fixing both namespaces across arbitrarily large inputs.
In particular this removes any need for [Field E] on geometric line IDs. -/
theorem reindex (h : Inputs V E K) : Inputs Nat K K := by
  obtain ⟨d,hd,run⟩ := h
  refine ⟨d,hd,?_⟩
  intro n
  obtain ⟨o,k,de⟩ := run (n+1)
  obtain ⟨v,_⟩ := o.s.exists_mem_of_ne_nil (by intro e; rw [e] at k;simp at k)
  have ne : o.lines ≠ [] := by
    intro e
    rw [e,List.length_nil,Nat.mul_zero,Nat.pow_two] at de
    have := Nat.le_mul_self o.s.length
    omega
  obtain ⟨i,_⟩ := o.lines.exists_mem_of_ne_nil ne
  obtain ⟨f,g,fg⟩ := encode o.s v id (fun _ _ e => e)
  obtain ⟨u,w,uw⟩ := encode o.lines i (fun m => (m:K)) (by
    intro a b eq
    apply Nat.le_antisymm
    · exact OrderedRing.le_of_natCast_le_natCast (R:=K) a b (by grind)
    exact OrderedRing.le_of_natCast_le_natCast (R:=K) b a (by grind))
  obtain ⟨r,size,count⟩ := transport o f g fg u w uw
  exact ⟨r,by omega,by rwa [size,count]⟩

end Entry101
#print axioms Entry101.reindex


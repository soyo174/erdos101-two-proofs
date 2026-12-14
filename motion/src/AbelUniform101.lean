import AbelIntegral101
import HolonomyStacks101

/-! A bounded integral trade in every sufficiently dense chart.  The
bound is before the chart, the group, and even the choices of reports. -/
namespace Array101.Abel.Lattice
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 1200000
variable {E V : Type} {s s' : List V} {t t' : List E} {r : Row V E} {m n : Nat}

theorem unitTrade.mono (tr : unitTrade t r m) (sub : t ⊆ t') (le : m ≤ n) :
    unitTrade t' r n := by
  obtain ⟨e,he,j,hj,ne,w,mem,cost,eq⟩ := tr
  exact ⟨e,sub he,j,sub hj,ne,w,fun _ h => sub (mem _ h),Nat.le_trans cost le,eq⟩

theorem unitTrade.copy (tr : unitTrade t r m) (g : Ground r s t) (g' : Ground r s' t')
    (same : face r s t = face r s' t') : unitTrade t' r m := by
  obtain ⟨f,_,inj,hf⟩ := transport g g' same
  have extend (i : E) : ∃ j : E, i ∈ t → j ∈ t' ∧ f (r.A i) = r.A j ∧
      f (r.B i) = r.B j ∧ f (r.C i) = r.C j := by
    by_cases hi : i ∈ t
    · obtain ⟨j,h,a,b,c,_⟩ := hf i hi
      exact ⟨j,fun _ => ⟨h,a,b,c⟩⟩
    exact ⟨i,fun h => False.elim (hi h)⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice extend
  obtain ⟨e,he,j,hj,ne,w,mem,cost,eq⟩ := tr
  obtain ⟨a,_,_,c⟩ := hp _ he
  obtain ⟨b,_,_,d⟩ := hp _ hj
  let v := w.map (fun z => (p z.1,z.2))
  refine ⟨p e,a,p j,b,?_,v,?_,?_,?_⟩
  · intro same
    exact ne (inj _ (g _ he).2.2.1 _ (g _ hj).2.2.1 (c.trans (same.trans d.symm)))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact (hp _ (mem _ hy)).1
  · simpa only [v,load,Hol.total,List.map_map,Function.comp_def] using cost
  intro G i α β γ
  rw [← c,← d]
  refine Eq.trans ?_ (eq (α ∘ f) (β ∘ f) (γ ∘ f))
  unfold signed v
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro z hz
  obtain ⟨_,X,Y,Z⟩ := hp _ (mem _ hz)
  simp only [Function.comp_apply,rel,X,Y,Z]

abbrev Form := List Nat × List ((Nat × Nat) × (Nat × Nat))

theorem uniform (r : Row V E) (F : List Form) :
    ∃ n, ∀ {s t}, face r s t ∈ F → Ground r s t → s.Nodup → Conflict t r → unitTrade t r n := by
  induction F with
  | nil => exact ⟨0,fun _ _ h => by contradiction⟩
  | cons A F ih =>
    obtain ⟨M,hM⟩ := ih
    by_cases H : ∃ s t, face r s t = A ∧ Ground r s t ∧ s.Nodup ∧ Conflict t r
    · obtain ⟨s,t,ok,g,nd,c⟩ := H
      obtain ⟨N,l⟩ := integral nd g c
      refine ⟨M+N,?_⟩
      intro S T h hG hN hC
      rcases List.mem_cons.mp h with q|y
      · exact (l.copy g hG (ok.trans q.symm)).mono (fun _ k => k) (by omega)
      exact (hM y hG hN hC).mono (fun _ k => k) (by omega)
    refine ⟨M,?_⟩
    intro S T h hG hN hC
    rcases List.mem_cons.mp h with q|y
    · exact False.elim (H ⟨S,T,q,hG,hN,hC⟩)
    exact hM y hG hN hC

open CapVal101 CapViewAD101
open Aperture101.Net (dots Shines)
open CapAD101 (Quad)

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

def LocalExchange (V K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Prop :=
  ∀ D : Nat, 0 < D → ∃ M B : Nat,
    ∀ {s : List V} {l : List (Quad V)} {x y : V → K} {Z},
      M ≤ s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      Shines l x y Z → Gap dots l x →
      s.length^2 ≤ D*l.length → unitTrade l dots B

theorem bounded (take : Hol.Physical.Pick V K) (law : NoCode V K) :
    LocalExchange V K := by
  intro D hd
  obtain ⟨N,hN⟩ := forced law (Nat.mul_pos (by decide : 0 < 6144) hd)
  let m := N + 24*D*N + 16
  obtain ⟨B,hB⟩ := uniform (V:=V) dots (faces (16*m))
  refine ⟨m,B,?_⟩
  intro s l x y Z big fr thin sh gap dense
  obtain ⟨U,A,_,ae,ga,tu,hi,lo,rich⟩ := take fr thin sh dense
    (by unfold m; omega) big
  have floor : N < U.length := by
    apply Nat.lt_of_not_ge
    intro small
    have s0 : U.length < m := by unfold m; omega
    have s1 : 24*D*U.length < m := by
      have b := Nat.mul_le_mul_left (24*D) small
      unfold m; omega
    have b := Nat.mul_lt_mul_of_lt_of_le s1 (Nat.le_of_lt s0) (by omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at b
    omega
  have g : Ground dots U A := ga.g.vertices
  have lim : A.length ≤ (16*m)^2 :=
    Nat.le_trans (Hol.Physical.sides ga).2.2 (Nat.pow_le_pow_left hi _)
  have subset := hN (Z:=Z) floor ga tu (fun e h => sh e (ae.subset h))
    (fun e he f hf => gap e (ae.subset he) f (ae.subset hf)) (by rwa [← Nat.pow_two])
  exact (hB (face_list hi lim g) g ga.nv subset).mono ae.subset (Nat.le_refl _)

end
end Array101.Abel.Lattice

#print axioms Array101.Abel.Lattice.bounded
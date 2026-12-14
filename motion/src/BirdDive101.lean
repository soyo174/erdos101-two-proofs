import BirdPeak101
namespace Array101.Bird
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

open Array101.Chime
open Aperture101.Motion (Diff Flux Keeps)
variable {s₁ s₂:List V} {r r' r₁ r₂:List K} {q₁ D H₀ g₀ b h₀:Nat} {T₁' : List (Quad V)}

variable {W₀:List (Quad V)} {Δ:Quad V→Quad V→Nat} {i₀ j₀:Step V}
  {𝔞 𝔟:List (Step V)} {g:Step V→Nat} {x' y':V→K} {w':Quad V→K×K}
variable {𝒞 : Canvas V K}

def ledger (U:K→Prop) (i:Step V) (x y:V→K) (w:Quad V→K×K):=
  Gen U (values i.labels i.marks x y w)

structure Honors (U:K→Prop) (a:List (Step V)) (C:Canvas V K) (B:Nat)
    (x y:V→K) (w:Quad V→K×K):Prop where
  best:∀i∈a,Crown U C i x y w ∧ Propagates i.labels i.marks x y w B
  same:a.Pairwise (fun i j=>Same (ledger U j x y w) (ledger U i x y w))

theorem reach (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞)
    (r:Room V R d H₀ B N) (U:K→Prop) (a:Estate R x y w 𝔞 𝒞)
    (i:i₀∈𝔞) (j:j₀∈𝔞) (u:j₀.marks⊆i₀.marks) (v:j₀.labels⊆i₀.labels)
    (ii:𝒞 i₀ x' y' w'):
    Same (ledger U j₀ x' y' w') (ledger U i₀ x' y' w'):=by
  have f:=(co.cells _ i).2.2.1
  have g:=(co.cells _ j).2.2.1
  have c:=a.2.1 _ i _ _ _ ii
  exact passage (r f.low c f.exp f.thick).1 U v g.raw.gr.nv u
    (Nat.le_trans f.high (Nat.mul_le_mul_left B g.low))

theorem reach_all (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞)
    (r:Room V R d H₀ B N) (U:K→Prop) (a:Estate R x y w 𝔞 𝒞)
    (sl:𝔟.Sublist 𝔞) (eng:∀i∈𝔟,Energy U 𝒞 i k) (n:0<𝔟.length):
    ∃x' y' w',Honors U 𝔟 𝒞 B x' y' w':=by
  have l:=crop co sl
  have h:∃i∈𝔟,∀j∈𝔟,j.marks⊆i.marks ∧ j.labels⊆i.labels:=by
    cases 𝔟 with
    | nil=>simp at n
    | cons i t=>
      refine ⟨i,.head _,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with v|v
      · exact v ▸ ⟨.refl _,.refl _⟩
      have u:=(List.pairwise_cons.mp l.next).1 _ v
      exact ⟨u.1,u.2.1⟩
  obtain ⟨i,hi,all⟩:=h
  obtain ⟨x₀,y₀,w₀,ii,p⟩:=(eng i hi).1
  have all' (j) (hj:j∈𝔟):𝒞 j x₀ y₀ w₀:=
    a.2.2 _ (sl.subset hi) _ (sl.subset hj) (all _ hj).1 (all _ hj).2 _ _ _ ii
  refine ⟨x₀,y₀,w₀,⟨?_,l.next.imp_of_mem ?_⟩⟩
  · intro j hj
    have f:=(l.cells _ hj).2.2.1
    have c:=a.2.1 _ (sl.subset hj) _ _ _ (all' _ hj)
    refine ⟨⟨all' _ hj,?_⟩,(r f.low c f.exp f.thick).1⟩
    intro x' y' w' s'
    have h:=cost_eq (reach co r U a (sl.subset hi) (sl.subset hj)
      (all _ hj).1 (all _ hj).2 ii)
    exact Nat.le_trans ((eng _ hj).2 _ _ _ s')
      (Nat.le_of_eq ((show score U j x₀ y₀ w₀=score U i x₀ y₀ w₀ from h).trans p).symm)
  intro i j hi hj u
  exact reach co r U a (sl.subset hi) (sl.subset hj) u.1 u.2.1 (all' _ hi)

theorem ascend (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞)
    (r:Room V R d H₀ B N) (U:K→Prop) (a:Estate R x y w 𝔞 𝒞)
    (big:(8192*d+1)*h₀<𝔞.length):
    ∃l:List (Step V),l.Sublist 𝔞 ∧ h₀<l.length ∧
      ∃x' y' w',Honors U l 𝒞 B x' y' w':=by
  obtain ⟨g,h⟩:=energies co r U a
  obtain ⟨k,n⟩:=many_repeats 𝔞 g (fun i j=>(h i j).1) big
  have z:(OrderCut.block 𝔞 g k).Sublist 𝔞:=OrderCut.sub
  refine ⟨_,z,n,reach_all (k:=k) co r U a z ?_ (by omega)⟩
  intro i hi
  rw [←(select_in hi).2]
  exact (h _ (z.subset hi)).2

end
end Array101.Bird

#print axioms Array101.Bird.ascend
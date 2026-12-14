import ChimeSteps101
namespace Array101.Chime
open Array101.Harp
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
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
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

variable {r₀ r₁ s₀ s₁:List V} {W W₀ W₁:List (Quad V)} 
  {ρ₀ ρ₁ :K} {𝔞 𝔟 D₀ D₁ D H₀ k₀ k₁ h₀ h₁ J₀ Q g₀ g₁ b₀ : Nat}
variable {u₀' u₁' : List V} {Δ:Quad V→Quad V→Nat} {U₀ U₁:List (Quad V)} {Z:Nat}

def Ready (x y:V→K) (w:Quad V→K×K) (R:K) (d B N H:Nat) :=
  ∀u:List V,∀F:List (Quad V),Raw u F x y w R→Strong u F H→
    N≤u.length→u.length≤B*N→u.length^2≤d*F.length→Firm u F x y w R d B N H

structure Cohort (x y:V→K) (w:Quad V→K×K) (R:K)
    (Δ:Quad V→Quad V→Nat) (d H N B q L:Nat)
    (W:List (Quad V)) (e:Quad V) (a:List (Step V)):Prop where
  cells:∀i∈a,i.marks⊆W ∧ e∈i.marks ∧
    Firm i.labels i.marks x y w R d B N H ∧ bundled Δ i.marks (q*i.labels.length)
  next:a.Pairwise (fun i j=>j.marks⊆i.marks ∧ j.labels⊆i.labels ∧ L*j.labels.length≤i.labels.length ∧
    depth i.labels i.marks x=depth j.labels j.marks x ∧
    Echoes i.labels i.marks j.labels j.marks x)

theorem many_repeats {I:Type} (l:List I) (f:I→Nat) (h:∀i∈l,f i≤d)
    (a:(d+1)*m<l.length):
    ∃c:Nat,m<(OrderCut.block l f c).length:=by
  have q:=OrderCut.complete (z:=f) (s:=List.range (d+1)) l
    (fun i u=>List.mem_range.mpr (Nat.lt_succ_of_le (h i u)))
  apply Classical.byContradiction
  intro no
  have g:=total_le (List.range (d+1)) (fun i=>(OrderCut.block l f i).length)
    m (fun i _=>Nat.le_of_not_gt (fun e=>no ⟨i,e⟩))
  rw [List.length_range] at g
  omega

theorem near_shrink {i j l d J:Nat}
    (hi:j≤d*m) (lo:l≤2*d*i) (wide:J*m≤l)
    (p:0<d) (g:2*d*N*d≤J): N*j≤i:=by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*d by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left N hi))
  have:=Nat.le_trans (Nat.mul_le_mul_right m g) (Nat.le_trans wide lo)
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Tower.trim {a:List (Step V)}
    (t:Tower x y w R Δ d H₀ m J n k W e a)
    (r:Ready x y w R (2*d) B N H₀)
    (dp:0<d) (lo:2*d*N≤n) (hi:d*k≤B*N)
    (rate:2*d*Q*d≤J) (big:(4096*(2*d)+1)*g₀<a.length):
    ∃l:List (Step V),g₀<l.length ∧ Cohort x y w R Δ (2*d) H₀ N B (m*(2*d)) Q W e l:=by
  have c (i) (u:i∈a):
      Firm i.labels i.marks x y w R (2*d) B N H₀:=by
    obtain ⟨_,_,f,v,h⟩:=t.head _ u
    refine r _ _ h.raw h.strong ?_ ?_ h.density
    · exact Nat.le_of_mul_le_mul_left (Nat.le_trans lo (Nat.le_trans f h.card))
        (show 0<2*d by omega)
    exact Nat.le_trans h.max (Nat.le_trans (Nat.mul_le_mul_left d v) hi)
  let D (i:Step V):=depth i.labels i.marks x
  obtain ⟨b,s⟩:=many_repeats a D (fun i j=>(c i j).small) big
  have l:(OrderCut.block a D b).Pairwise (before J):=t.pair.filter _
  refine ⟨_,s,⟨?_,l.imp_of_mem ?_⟩⟩
  · intro i h
    have u: i∈a:=(select_in h).1
    obtain ⟨sub,et,_,_,p⟩:=t.head _ u
    refine ⟨sub,et,c i u,fun f hf g hg=>Nat.le_trans (p.width _ hf _ hg) ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left m p.card
  intro i j v₁ v₂ o
  obtain ⟨i₁,e₁⟩:=select_in v₁
  obtain ⟨j₁,e₂⟩:=select_in v₂
  have p:depth i.labels i.marks x=depth j.labels j.marks x:=e₁.trans e₂.symm
  have f:=(c i i₁).bridge (c j j₁) o.1
  have a:=t.head _ i₁
  have b:=t.head _ j₁
  exact ⟨o.1,(c i i₁).contained (c j j₁) o.1,
    near_shrink b.2.2.2.2.max a.2.2.2.2.card o.2 dp rate,p,f.2 (Nat.le_of_eq p.symm)⟩

end
end Array101.Chime

#print axioms Array101.Chime.Tower.trim
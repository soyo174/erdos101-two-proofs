import ChimeBands101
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

theorem saturate (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (A D:Nat) (a:0<A) (b:0<D):
    ∃d q:Nat,0<d ∧ ∀h:Nat,∃H:Nat,0<H ∧ ∀L:Nat,∃B Γ M:Nat,0<Γ ∧ 0<M ∧
    ∀N≥M,∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    Raw s t x y w (A:K)→s.length^2≤D*t.length→ Γ*N≤s.length→
    ∃P:List (Quad V), P.Sublist t ∧ s.length^2≤16*D*P.length ∧
    ∀e∈P,∃l:List (Step V),h<l.length ∧
      Cohort x y w (A:K) (Radar.dist s x y w) d H N B q L t e l:=by
  let d:=amp A (8*D) (16*D)
  have dp:0<d:=amp_pos _ _ _
  refine ⟨2*d,diameter (16*D)*(2*d),by omega,?_⟩
  intro h
  let m:=2*((4096*(2*d)+1)*h)+1
  let H:=wall d (m*(16*D))*d
  have mp:0<m:=by unfold m;omega
  have hp:0<H:=Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<8)
    (Nat.pow_pos dp)) (Nat.mul_pos mp (by omega))) dp
  refine ⟨H,hp,?_⟩
  intro L
  let J:=wall d (m*(16*D))*diameter (16*D)+2*d*L*d+1
  let B:=d*(J^m*(2*d))
  let Γ:=256*(16*D)*(J^m*(2*d))
  have jp:0<J:=by unfold J;omega
  have gp:0<Γ:=Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos jp) (by omega))
  have rp:0≤(A:K):=by grind
  obtain ⟨M,mp₀,prep⟩:=prepare law cg bar cp (A:K) (2*d) B H rp (by omega) hp
  refine ⟨B,Γ,M,gp,mp₀,?_⟩
  intro N nm s t x y w r big bound
  have sz:256*(16*D)*(J^m*(2*d*N))≤s.length:=by
    unfold Γ at bound
    simpa only [Nat.mul_assoc] using bound
  obtain ⟨P,i,b,w₀⟩:=assemblies r (Nat.mul_pos (show 0<2*d by omega) (show 0<N by omega))
    b a big sz (by change wall d _ * _ ≤ J;unfold J;omega) jp mp
  refine ⟨P,i,b,?_⟩
  intro e he
  obtain ⟨l,j,g⟩:=w₀ _ he
  have hd:Ready x y w (A:K) (2*d) B N H:=fun _ _=>prep N nm
  exact g.trim hd dp (Nat.le_refl _) (by change d*_≤B*N;unfold B;simp only [Nat.mul_assoc,Nat.le_refl])
    (by change 2*d*L*d≤J;unfold J;omega) (by change (4096*(2*d)+1)*h<l.length;unfold m at j;omega)

end
end Array101.Chime

#print axioms Array101.Chime.saturate
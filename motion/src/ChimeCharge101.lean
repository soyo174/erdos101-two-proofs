import ChimeRank101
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

theorem unlock (h:Normed s t x B ρ)
    (p:0≤ρ) (ui:s₁⊆s) (nd:s₁.Nodup) (b:s.length≤B*s₁.length):
    Key (Scalar t x) s s₁:=by
  have a:s.length≤B*count s (·∈s₁):=
    Nat.le_trans b (Nat.mul_le_mul_left _ (nd.length_le_of_subset
      (show s₁ ⊆ Hol.select s (·∈s₁) from fun _ hi=>Abel.selected.mpr ⟨ui hi,hi⟩)))
  rintro z ⟨S,T,g⟩ c i hi
  have v:=h.control g _ a p (C:=0)
    (fun _ _ q=>by rw [c _ q];unfold rad;grind) i hi
  unfold rad at v
  grind

structure Firm (s:List V) (t:List (Quad V)) (x y:V→K) (w:Quad V→K×K)
    (R:K) (d B N H:Nat):Prop where
  raw:Raw s t x y w R
  exp:Strong s t H
  low:N≤s.length
  high:s.length≤B*N
  thick:s.length^2≤d*t.length
  uses:∀p∈s,∃e∈t,attends e p
  small:depth s t x≤4096*d
  opens:∀{u:List V},u⊆s→u.Nodup→N≤u.length→Key (Scalar t x) s u

theorem prepare (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B H:Nat) (rp:0≤R) (hd:0<d) (hp:0<H):
    ∃n:Nat,0<n ∧ ∀N≥n,∀{s:List V} {t:List (Quad V)} {x y:V→K}
    {w:Quad V→K×K},Raw s t x y w R→Strong s t H→
      N≤s.length→s.length≤B*N→s.length^2≤d*t.length→Firm s t x y w R d B N H:=by
  obtain ⟨m,mp,L,p,q⟩:=force law cg bar cp R H (B+2*d) rp hp (by omega)
  refine ⟨m+4*H+2*d*(4*d),by omega,?_⟩
  intro N h s t x y w r e u v g
  have k:Wave.Normed s t x (B+2*d) L:=q (by omega) r e
  have l:0≤L:=by grind
  refine ⟨r,e,u,v,g,?_,?_,?_⟩
  · intro i hi
    have b:=enough r e (by omega) i hi
    have a:=Nat.div_pos (show 4*H≤s.length by omega) (show 0<4*H by omega)
    obtain ⟨z,j⟩:=List.exists_mem_of_length_pos (show 0<(pencil t i).length by omega)
    exact ⟨z,(Net.mem.mp j).1,(Net.mem.mp j).2⟩
  · obtain ⟨s₁,j,t₁,i,r₁,a,_,e₁⟩:=strong r (by omega) g
    have ok:=unlock k l j.subset (r.gr.nv.sublist j)
      (Nat.le_trans a (Nat.mul_le_mul_right _ (by omega)))
    have sz:4*d≤s₁.length:=Nat.le_of_mul_le_mul_left
      (Nat.le_trans (show 2*d*(4*d)≤s.length by omega) a) (show 0<2*d by omega)
    obtain ⟨F,n,keys⟩:=key cp r₁ e₁ sz hd
    exact Nat.le_trans (short (pull i ok keys)) n
  intro u m n l₁
  exact unlock k l m n (Nat.le_trans v (Nat.mul_le_mul (by omega) l₁))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Firm.contained (a:Firm s t x y w R d B N h₀)
    (b:Firm s₁ l x y w R d B N h₀) (u:l⊆t):
    s₁⊆s:=by
  intro i hi
  obtain ⟨e,h,g⟩:=b.uses _ hi
  exact incident_mem a.raw.gr (u h) g

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Firm.transition (a:Firm s t x y w R d B N h₀)
    (b:Firm s₁ l x y w R d B N h₀) (u:l.Sublist t):
    depth s t x≤depth s₁ l x ∧ (depth s₁ l x≤depth s t x→Echoes s t s₁ l x):=by
  have k:=a.opens (a.contained b u.subset) b.raw.gr.nv b.low
  exact ⟨depth_le u k,extend u k⟩

end
end Array101.Chime

#print axioms Array101.Chime.prepare
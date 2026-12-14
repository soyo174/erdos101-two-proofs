import ChimeCover101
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
variable {V K : Type} [Field K] [LE K]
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

structure Step (V:Type) where
  labels:List V
  marks:List (Quad V)
  width:Nat

def before (b:Nat) (i j:Step V):=j.marks⊆i.marks ∧ b*j.width≤i.width

structure Tower (x y:V→K) (w:Quad V→K×K) (R:K)
    (Δ:Quad V→Quad V→Nat) (d h m b n k:Nat) (W:List (Quad V))
    (e:Quad V) (a:List (Step V)):Prop where
  head:∀i∈a,i.marks⊆W ∧ e∈i.marks ∧ n≤i.width ∧ i.width≤k ∧
    Gem x y w R Δ d h i.width m i.labels i.marks
  pair:a.Pairwise (before b)

theorem positive_count {A:Type} {l:List A} {p:A→Prop} {i:A} (h:i∈l) (t:p i):
    0<count l p:=List.length_pos_of_mem (Abel.selected.mpr ⟨h,t⟩:i∈Hol.select l p)

theorem null_count {A:Type} {l:List A} {p:A→Prop} (t:∀e∈l,¬p e):
    count l p=0:=by
  have h:Hol.select l p=[]:=List.eq_nil_iff_forall_not_mem.mpr
    (fun _ g=>t _ (select_in g).1 (select_in g).2)
  change (Hol.select l p).length=0
  rw [h];rfl

theorem absorb (g:Raw s t x y w R) (sg:Strong s t H₀) (u:t⊆W)
    (h:e∈t) (j:e∈l) (d:bundled Δ t m) (b:guard Δ m W l):
    t⊆l:=by
  let P:=fun p=>∃f∈t,f∈l ∧ ∃i:Role,name i f=p
  have r {f:Quad V} (ft:f∈t) (i:Role) (v:P (name i f)):f∈l:=by
    obtain ⟨g,u₁,u₂,k,w⟩:=v
    exact b _ u₂ _ (u ft) (d g u₁ f ft) ⟨k,i,w⟩
  have z:=sg P
  have nil:count t (link P)=0:=by
    apply null_count
    rintro f ft ⟨i,j,a,b⟩
    exact b ⟨f,ft,r ft i a,j,rfl⟩
  rw [nil,Nat.mul_zero] at z
  have q:=positive_count (p:=P) (designate g.gr .A e h) ⟨e,h,j,.A,rfl⟩
  intro f ft
  apply r ft .A
  apply Classical.byContradiction
  intro no
  have u:=positive_count (p:=fun i=>¬P i) (designate g.gr .A f ft) no
  exact Nat.not_le_of_gt (Nat.mul_pos q u) z

variable {𝕋:List (Step V)} {b₁:Nat}

theorem Tower.shift (t:Tower x y w R Δ d H₀ m b₁ n k W e 𝕋)
    (s:W⊆W₁) (hi:k≤M):
    Tower x y w R Δ d H₀ m b₁ n M W₁ e 𝕋:=by
  refine ⟨?_,t.pair⟩
  intro i j
  obtain ⟨u,h,r,v,q⟩:=t.head i j
  exact ⟨List.Subset.trans u s,h,r,Nat.le_trans v hi,q⟩

theorem Tower.charge (t:Tower x y w R Δ d H₀ m b₁ n k W e 𝕋)
    (s:W⊆W₁) (hi:n≤M) (lo:b₁*k≤M) (hm:k≤M):
    ∃a:List (Step V),Tower x y w R Δ d H₀ m b₁ n M W₁ e a ∧
      J+1-a.length≤(J-𝕋.length)+yes (bad x y w R Δ d H₀ M m (m*k) W₁ W e):=by
  by_cases h:bad x y w R Δ d H₀ M m (m*k) W₁ W e
  · have v:Tower x y w R Δ d H₀ m b₁ n M W₁ e 𝕋:=by
      refine ⟨?_,t.pair⟩
      intro i j
      obtain ⟨u,b,r,p,q⟩:=t.head i j
      exact ⟨List.Subset.trans u s,b,r,by omega,q⟩
    refine ⟨𝕋,v,?_⟩
    rw [yes,if_pos h];omega
  obtain ⟨u,F,a,b,c,z⟩:=Classical.byContradiction h
  refine ⟨⟨u,F,M⟩::𝕋,⟨?_,List.pairwise_cons.mpr ⟨?_,t.pair⟩⟩,by simp⟩
  · intro i j
    rcases List.mem_cons.mp j with rfl|j
    · exact ⟨a,b,hi,Nat.le_refl _,c⟩
    exact (t.shift s (by omega)).head _ j
  intro i j
  obtain ⟨u₁,m₁,_,l,q⟩:=t.head i j
  have w:bundled Δ i.marks (m*k):=fun _ x _ y=>Nat.le_trans (q.width _ x _ y)
    (Nat.mul_le_mul_left m l)
  exact ⟨absorb q.raw q.strong u₁ m₁ b w z,Nat.le_trans (Nat.mul_le_mul_left b₁ l) lo⟩
 
omit [LE K] in
theorem response (a:l⊆t) (j:Key (Scalar t x) s s₁):
    depth s t x≤depth s₁ l x ∧ (depth s₁ l x≤depth s t x→Echoes s t s₁ l x):=by
  let U:=Hol.select t (·∈l)
  have u:U.Sublist t:=List.filter_sublist
  have sub:l⊆U:=fun _ h=>Abel.selected.mpr ⟨a h,h⟩
  have rev:U⊆l:=fun _ h=>(select_in h).2
  have q:Scalar U x=Scalar l x:=by
    funext z;apply propext
    constructor
    · rintro ⟨S,T,g⟩
      exact ⟨S,T,fun _ h=>g _ (sub h)⟩
    rintro ⟨S,T,g⟩
    exact ⟨S,T,fun _ h=>g _ (rev h)⟩
  have k:depth s₁ U x=depth s₁ l x:=congrArg (fun P=>(Classical.choose (cheapest s₁ P)).length) q
  rw [←k]
  refine ⟨depth_le u j,fun h=>?_⟩
  have r:=extend u j h
  unfold Echoes at *
  rw [q] at r;exact r

theorem Firm.bridge (a:Firm s t x y w R d B N h₀)
    (b:Firm s₁ l x y w R d B N h₀) (u:l⊆t):
    depth s t x≤depth s₁ l x ∧ (depth s₁ l x≤depth s t x→Echoes s t s₁ l x):=
  response u (a.opens (a.contained b u) b.raw.gr.nv b.low)

end
end Array101.Chime

#print axioms Array101.Chime.Tower.charge
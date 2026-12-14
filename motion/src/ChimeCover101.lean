import ChimeScaffold101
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

def guard (Δ:Quad V→Quad V→Nat) (g:Nat) (W F:List (Quad V)):=
  ∀e∈F,∀f∈W,Δ e f≤g→touch e f→f∈F

def glow (x y:V→K) (w:Quad V→K×K) (R:K)
    (Δ:Quad V→Quad V→Nat) (d h k m g:Nat)
    (W P:List (Quad V)) (e:Quad V):=
  ∃u:List V,∃F:List (Quad V),F⊆W ∧ e∈F ∧ Gem x y w R Δ d h k m u F ∧ guard Δ g P F

theorem glue {I:Type} {W F P Q:List I} (nd:W.Nodup) (a:partitioned W F P Z)
    (b:Q.Sublist P) (c:Z*P.length≤Z*Q.length+P.length):
    ∃U:List I,U.Sublist W ∧ (∀e,e∈U ↔ e∈F ∨ e∈Q) ∧ Z*W.length≤Z*U.length+W.length:=by
  obtain ⟨s,t,v,p⟩:=a
  let U:=Hol.select W (·∈F++Q)
  have l:F++Q⊆U:=by
    intro e he
    have g:e∈W:=(List.append_subset.mpr ⟨s.subset,(b.trans t).subset⟩) he
    exact Abel.selected.mpr ⟨g,he⟩
  have n:(F++P).Nodup:=List.nodup_append.mpr
    ⟨nd.sublist s,nd.sublist t,fun _ he _ hf eq=>v _ hf (eq ▸ he)⟩
  have m:(F++Q).Nodup:=List.nodup_append.mpr
    ⟨nd.sublist s,nd.sublist (b.trans t),fun _ he _ hf eq=>v _ (b.subset hf) (eq ▸ he)⟩
  have h:=n.length_le_of_subset (List.append_subset.mpr ⟨s.subset,t.subset⟩ : F++P⊆W)
  have j:=m.length_le_of_subset l
  rw [List.length_append] at h j
  refine ⟨U,List.filter_sublist,
    fun e=>⟨fun z=>List.mem_append.mp (select_in z).2,fun z=>l (List.mem_append.mpr z)⟩,?_⟩
  have:=Nat.mul_le_mul_left Z j
  rw [Nat.mul_add] at p this
  omega

theorem both_side {I:Type} {W F P:List I} (nd:W.Nodup) (a:partitioned W F P Z) :
    F.length+P.length≤W.length:=by
  obtain ⟨s,t,v,_⟩:=a
  have n:(F++P).Nodup:=List.nodup_append.mpr
    ⟨nd.sublist s,nd.sublist t,fun _ he _ hf eq=>v _ hf (eq ▸ he)⟩
  simpa using n.length_le_of_subset (List.append_subset.mpr ⟨s.subset,t.subset⟩ : F++P⊆W)

def bad (x y:V→K) (w:Quad V→K×K) (R:K)
    (Δ:Quad V→Quad V→Nat) (d h k m g:Nat) (W P:List (Quad V)) (e:Quad V):=
  ¬glow x y w R Δ d h k m g W P e

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem cost {Q U:List (Quad V)} (nd:U.Nodup) (flip:∀i j,Δ i j=Δ j i)
    (em:Gem x y w R Δ d H₀ k m s t) (a:partitioned W t W₀ Z)
    (j:splitBy Δ g₀ t W₀) (b:Q.Sublist W₀) (l:∀e,e∈U ↔ e∈t ∨ e∈Q):
    count U (bad x y w R Δ d H₀ k m g₀ W U)≤count Q (bad x y w R Δ d H₀ k m g₀ W₀ Q):=by
  unfold count
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro e he
  have z:e∈U:=(select_in he).1
  have h:¬glow x y w R Δ d H₀ k m g₀ W U e:=(select_in he).2
  have q:e∈Q:=by
    apply ((l e).mp z).resolve_left
    intro et
    apply h
    refine ⟨s,t,a.1.subset,et,em,?_⟩
    intro i it f fh near adj
    exact ((l f).mp fh).resolve_right (fun m=>j _ it _ (b.subset m) near adj)
  apply Abel.selected.mpr
  refine ⟨q,?_⟩
  rintro ⟨u,F,sub,m,g,dense⟩
  apply h
  refine ⟨u,F,List.Subset.trans sub a.2.1.subset,m,g,?_⟩
  intro i it f fh near adj
  rcases (l f).mp fh with ft|fq
  · exact (j _ ft _ (sub it) (by rw [flip];exact near) adj.flip).elim
  exact dense _ it _ fq near adj

theorem Venue.cover {W:List (Quad V)} (a:Venue s t x y w 𝔞 H₀ W)
    (p:0<k) (b:0<B) (j:256*B*k≤s.length) (z:0<Z) (g:wall (amp 𝔞 H₀ B) Z*g₀≤k):
    let d:=amp 𝔞 H₀ B
    ∃P:List (Quad V),P.Sublist W ∧ Z*W.length≤Z*P.length+W.length ∧
      B*count P (bad x y w (𝔞:K) (Radar.dist s x y w) d (wall d Z*d) k (diameter B) g₀ W P)
         ≤s.length*s.length:=by
  by_cases m:s.length*s.length≤B*W.length
  · obtain ⟨u,_,F,P,e,i,h,f⟩:=a.draw p b j m z g
    have n:=a.arena.graph.nd.sublist a.sub
    have pw:=both_side n i
    obtain ⟨Q,kq,qc,cc⟩:=cover (a.subset i.2.1) p b j z g
    obtain ⟨U,v,l,cl⟩:=glue n i kq qc
    have cheap:=cost (n.sublist v) (Radar.flip s x y w) e i h kq l
    exact ⟨U,v,cl,Nat.le_trans (Nat.mul_le_mul_left B cheap) cc⟩
  exact ⟨W,List.Sublist.refl _,by omega,Nat.le_trans
    (Nat.mul_le_mul_left B (List.length_filter_le _ _)) (Nat.le_of_not_ge m)⟩
termination_by W.length
decreasing_by omega

end
end Array101.Chime

#print axioms Array101.Chime.Venue.cover
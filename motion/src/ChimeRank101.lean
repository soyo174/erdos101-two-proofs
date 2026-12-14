import HarpFrame101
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
variable {V K : Type} [Field K] 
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

theorem cheapest (s:List V) (P:(V→K)→Prop):
    ∃F:List V,Key P s F ∧ ∀G:List V,Key P s G→F.length≤G.length:=by
  suffices ∀n:Nat,∀L:List V,Key P s L→L.length≤n→∃F:List V,
      Key P s F ∧ ∀G:List V,Key P s G→F.length≤G.length from
    this s.length s (fun _ _ a=>a) (Nat.le_refl _)
  intro n
  induction n with
  | zero=>exact fun L k h=>⟨L,k,fun _ _=>by omega⟩
  | succ n ih=>
    intro L k h
    by_cases ok:∀G:List V,Key P s G→L.length≤G.length
    · exact ⟨L,k,ok⟩
    obtain ⟨G,nk⟩:=Classical.not_forall.mp ok
    have a:Key P s G:=Classical.byContradiction (fun q=>nk (fun t=>(q t).elim))
    have b:¬L.length≤G.length:=fun t=>nk (fun _=>t)
    exact ih _ a (by omega)

def hub (s:List V) (t:List (Quad V)) (x:V→K) : List V:=
  Classical.choose (cheapest s (Scalar t x))

def depth (s:List V) (t:List (Quad V)) (x:V→K):Nat:=(hub s t x).length

theorem pins (s:List V) (t:List (Quad V)) (x:V→K):Key (Scalar t x) s (hub s t x):=
  (Classical.choose_spec (cheapest s (Scalar t x))).1

theorem short (k:Key (Scalar t x) s F):depth s t x≤F.length:=
  (Classical.choose_spec (cheapest s (Scalar t x))).2 _ k

theorem exchange (z:V→K) (sp:Space P) (zero:P (fun _=>0))
    (u:∀f,P f→∀c:K,Dark F (fun i=>f i-c*z i)→c=0):
    ∃G:List V,G.length<F.length ∧ ∀f,P f→Dark G f→Dark F f:=by
  induction F with
  | nil=>have z:=u _ zero 1 (fun _ h=>by contradiction);grind
  | cons i F ih=>
    by_cases q:∀f,P f→∀c:K,Dark F (fun i=>f i-c*z i)→c=0
    · obtain ⟨G,h,k⟩:=ih q
      refine ⟨i::G,by simpa using h,?_⟩
      intro f p b j hj
      rcases List.mem_cons.mp hj with rfl|v
      · exact b _ List.mem_cons_self
      exact k _ p (fun _ c=>b _ (List.mem_cons_of_mem _ c)) j v
    obtain ⟨f,h⟩:=Classical.not_forall.mp q
    have a:P f:=Classical.byContradiction (fun m=>h (fun n=>(m n).elim))
    obtain ⟨c,hc⟩:=Classical.not_forall.mp (show ¬∀c:K,Dark F (fun i=>f i-c*z i)→c=0 from
      fun b=>h (fun _=>b))
    have d:Dark F (fun i=>f i-c*z i):=Classical.byContradiction (fun m=>hc (fun n=>(m n).elim))
    have no:c≠0:=fun n=>hc (fun _=>n)
    refine ⟨F,by simp,?_⟩
    intro g p b j hj
    rcases List.mem_cons.mp hj with rfl|v
    · apply Classical.byContradiction
      intro g₀
      apply no
      apply u _ (sp.erase a p ((f j-c*z j)*(g j)⁻¹))
      intro i hi
      rcases List.mem_cons.mp hi with rfl|v
      · grind
      have k:=d _ v
      have l:=b _ v
      simp only at k ⊢
      grind
    exact b _ v

def Echoes (s₀:List V) (t₀:List (Quad V)) (s₁:List V) (t₁:List (Quad V)) (x:V→K):=
  Key (Scalar t₀ x) s₀ s₁ ∧ ∀z,Scalar t₁ x z→∃f,Scalar t₀ x f∧∀i∈s₁,f i=z i

theorem pull (a:l.Sublist t) (j:Key (Scalar t x) s s₁) (k:Key (Scalar l x) s₁ F):
    Key (Scalar t x) s F:=by
  rintro z ⟨U,W,h⟩ d
  exact j _ ⟨_,_,h⟩ (k _ ⟨_,_,h.restrict a⟩ d)

theorem depth_le (a:l.Sublist t) (j:Key (Scalar t x) s s₁) :
    depth s t x≤depth s₁ l x:=short (pull a j (pins _ _ _))

theorem extend (a:l.Sublist t) (j:Key (Scalar t x) s s₁)
    (e:depth s₁ l x≤depth s t x):Echoes s t s₁ l x:=by
  refine ⟨j,?_⟩
  intro z hz
  apply Classical.byContradiction
  intro no
  have u (f:V→K) (hf:Scalar t x f) (c:K)
      (h:Dark (hub s₁ l x) (fun i=>f i-c*z i)):c=0:=by
    apply Classical.byContradiction
    intro nz
    apply no
    refine ⟨_,(scalar t x).mul hf c⁻¹,?_⟩
    rcases hf with ⟨S,T,b⟩
    have q:=pins s₁ l x _ ((scalar l x).erase ⟨_,_,b.restrict a⟩ hz c) h
    intro i hi
    have k:=q _ hi
    simp only at k ⊢
    grind
  have zero:Scalar t x (fun _=>0):=⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩
  obtain ⟨G,g,m⟩:=exchange z (scalar t x) zero u
  have k:=pull a j (pins _ _ _)
  have sm:=short (s:=s) (t:=t) (x:=x) (F:=G) (fun f h v=>k _ h (m f h v))
  unfold depth at *
  omega

end
end Array101.Chime

#print axioms Array101.Chime.extend
import HarpStart101
namespace Array101.Harp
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


def echo (L:List (V→K)) (α:(V→K)→K) (p:V):=tot L (fun f=>α f*f p)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tail (L:List (V→K)) (α:(V→K)→K) (f:V→K) (p:V):
    echo (f::L) α p=α f*f p+echo L α p:=tc .. 

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mute (α:(V→K)→K) (l:∀z∈L,z p=0): echo L α p=0:=by
  induction L with
  | nil=>exact tn _
  | cons f L ih=>
    rw [tail,l _ List.mem_cons_self,ih (fun _ h=>l _ (List.mem_cons_of_mem _ h))]
    grind

def overwrite (α:(V→K)→K) (f:V→K) (a:K):=fun g=>if g=f then a else α g

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem copy (α:(V→K)→K) (k:f∉L) (a:K) (p:V) :
    echo L (overwrite α f a) p=echo L α p:=by
  induction L with
  | nil=>rfl
  | cons g L ih=>
    have s:g≠f:=fun h=>k (by rw [h];exact List.mem_cons_self)
    rw [tail,tail,ih (fun j=>k (List.mem_cons_of_mem _ j))]
    simp [overwrite,s]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem include_head (α:(V→K)→K) (k:f∉L) (a:K) (p:V) :
    echo (f::L) (overwrite α f a) p=a*f p+echo L α p:=by
  rw [tail,copy α k];simp [overwrite]

def rate (K:Type) [Field K]:Nat→K
  | 0=>1
  | n+1=>2*rate K n

theorem pay (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] (n:Nat):1≤rate K n:=by
  induction n with
  | zero=>rw [rate];grind
  | succ n ih=>rw [rate];grind

structure Rack (s:List V) (P:(V→K)→Prop) (L:List (V→K)) (n:Nat) : Prop where
  nd:L.Nodup
  len:L.length≤n
  space:∀f∈L,P f
  scale:∀f∈L,∀i∈s,rad (f i)≤1
  spans:∀z,P z→∃a:(V→K)→K,∀i∈s,z i=echo L a i
  bound:∀a:(V→K)→K,∀D:K,0≤D→(∀i∈s,rad (echo L a i)≤D)→
    ∀f∈L,rad (a f)≤rate K n*D

theorem normalized (a:Space P) (g:P z) (u:¬Dark s z):
    ∃f:V→K,P f ∧ (∀i∈s,rad (f i)≤1) ∧ ∃p∈s,f p=1:=by
  obtain ⟨r,p,c,m⟩:=extreme z s
  have nz:r≠0:=by
    intro e
    apply u
    intro i hi
    have:=c _ hi
    unfold Box at this
    grind
  obtain ⟨i,hi,k⟩:=m.resolve_left nz
  have q:z i≠0:=by grind
  refine ⟨fun j=>(z i)⁻¹*z j,a.mul g _,?_,i,hi,Field.inv_mul_cancel q⟩
  intro j hj
  apply (rad_box _ _).mpr
  simp only;rw [show (z i)⁻¹*z j=z j/z i by rw [Field.div_eq_mul_inv];grind]
  apply Glint.magnify q
  have h:=c _ hj
  unfold Box at *
  unfold magnitude
  split <;> grind

theorem Rack.lift (p₀:Space P) (g:P f) (b:∀i∈s,rad (f i)≤1) (h:p∈s) (u:f p=1)
    (l:Rack s (fun z=>P z∧z p=0) L n):Rack s P (f::L) (n+1):=by
  have ne:f∉L:=fun j=>by have no: f p=0:=(l.space _ j).2;grind
  refine ⟨List.nodup_cons.mpr ⟨ne,l.nd⟩,by simpa using Nat.succ_le_succ l.len,?_,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|j
    · exact g
    exact (l.space _ j).1
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|j
    · exact b
    exact l.scale _ j
  · intro z hz
    obtain ⟨a,c⟩:=l.spans _ ⟨p₀.erase hz g (z p),by grind⟩
    refine ⟨overwrite a f (z p),?_⟩
    intro i hi
    rw [include_head a ne]
    have:=c _ hi
    grind
  intro a D d k
  have v:=k p h
  rw [tail,u,mute a (fun _ t=>(l.space _ t).2)] at v
  have x:rad (a f)≤D:=by simpa only [Semiring.mul_one,Semiring.add_zero] using v
  have y:∀i∈s,rad (echo L a i)≤2*D:=by
    intro i hi
    have v:=k i hi
    rw [tail] at v
    have z:=OrderedRing.mul_le_mul_of_nonneg_left (b _ hi) (mag_nonneg (a f))
    have e:rad (a f*f i)≤D:=by rw [mag_mul];grind
    unfold rad at v e ⊢;grind
  intro j hj
  rw [rate]
  rcases List.mem_cons.mp hj with rfl|e
  · have:=OrderedRing.mul_le_mul_of_nonneg_right (pay K n) d
    grind
  have:=l.bound a (2*D) (by grind) y j e
  grind

theorem rack (a:Space P) (key:Key P s F) (cap:F.length≤n): ∃L,Rack s P L n:=by
  induction n using Nat.strongRecOn generalizing F P with
  | ind n ih=>
  by_cases z:∀g,P g→Dark s g
  · refine ⟨[],by simp,by simp,by simp,by simp,?_,by simp⟩
    intro f h
    exact ⟨fun _=>0,fun i hi=>(z _ h i hi).trans (tn _).symm⟩
  obtain ⟨g,h⟩:=Classical.not_forall.mp z
  have j:P g:=Classical.byContradiction (fun u=>h (fun k=>(u k).elim))
  obtain ⟨f,hf,u,p,hp,b⟩:=normalized a j (fun k=>h (fun _=>k))
  obtain ⟨G,small,y⟩:=trade a (fun z w k=>key z w k _ hp) hf (by grind)
  cases n with
  | zero=>omega
  | succ n=>
    have m:Key (fun z=>P z∧z p=0) s G:=fun z i v=>key z i.1 (y z i.1 i.2 v)
    obtain ⟨L,l⟩:=ih n (by omega) (a.fix p) m (show G.length≤n by omega)
    exact ⟨_,l.lift a hf u hp b⟩


end
end Array101.Harp

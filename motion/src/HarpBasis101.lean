import HarpRack101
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

def unity : V→K := fun _=>1

def rent (d:Nat) (R:K):K:=rate K (4096*d)*(2+4*R)

structure Basis (s:List V) (t:List (Quad V)) (x:V→K) (L:List (V→K)) (d:Nat) (R:K):Prop where
  nd:(unity::x::L).Nodup
  len:L.length≤4096*d
  lives:∀f∈x::L,Scalar t x f
  scale:∀f∈L,∀p∈s,rad (f p)≤1
  spans:∀z,Scalar t x z→∃a:(V→K)→K,∀p∈s,z p=echo (unity::x::L) a p
  bound:∀a:(V→K)→K,∀D:K,0≤D→(∀p∈s,rad (echo (unity::x::L) a p)≤D)→
    ∀f∈unity::x::L,rad (a f)≤rent d R*D

theorem rent_big {R:K} (h:0≤R) (d:Nat):2+4*R≤rent d R:=by
  have:=OrderedRing.mul_le_mul_of_nonneg_right (pay K (4096*d)) (show 0≤2+4*R by grind)
  unfold rent;grind

theorem first_two {x y D a b:K} (g:x+1≤y) (p:rad x≤R) (u:rad (b+a*x)≤D) (v:rad (b+a*y)≤D) :
    rad a≤2*D ∧ rad b≤(1+2*R)*D:=by
  have low:=OrderedRing.mul_le_mul_of_nonneg_left (show 1≤y-x by grind) (mag_nonneg a)
  have m:=rad_add (b+a*y) (-(b+a*x))
  rw [show b+a*y+ -(b+a*x)=a*(y-x) by grind,mag_mul,
    show rad (-(b+a*x))=rad (b+a*x) by unfold rad;grind,
    show rad (y-x)=y-x by unfold rad;grind] at m
  have h:rad a≤2*D:=by grind
  have hb:=rad_add (b+a*x) (-(a*x))
  rw [show b+a*x+ -(a*x)=b by grind,
    show rad (-(a*x))=rad (a*x) by unfold rad;grind,mag_mul] at hb
  have:=OrderedRing.mul_le_mul_of_nonneg_left p (mag_nonneg a)
  have:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤R by have:=mag_nonneg x;grind)
  exact ⟨h,by grind⟩

theorem relay {a:(V→K)→K} {D:K} (p₀:p∈s) (q₀:q∈s) (g:x p+1≤x q)
    (bx:∀i∈s,rad (x i)≤R)
    (l:Rack s (fun f=>(Scalar t x f ∧ f p=0) ∧ f q=0) L (4096*d))
    (nn:0≤D) (cl:∀i∈s,rad (echo (unity::x::L) a i)≤D):
    ∀f∈unity::x::L,rad (a f)≤rent d R*D:=by
  have u:=cl p p₀
  have v:=cl q q₀
  rw [tail,tail,mute a (fun _ t=>(l.space _ t).1.2)] at u
  rw [tail,tail,mute a (fun _ t=>(l.space _ t).2)] at v
  simp only [unity,Semiring.mul_one,Semiring.add_zero] at u v
  obtain ⟨xk,bk⟩:=first_two g (bx _ p₀) u v
  have rp:0≤R:=by have:=bx _ p₀;have:=mag_nonneg (x p);grind
  have cap:=OrderedRing.mul_le_mul_of_nonneg_right (rent_big rp d) nn
  have aux:=OrderedRing.mul_le_mul_of_nonneg_right rp nn
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hf
  · grind
  rcases List.mem_cons.mp hf with rfl|hf
  · grind
  have sm:∀i∈s,rad (echo L a i)≤(2+4*R)*D:=by
    intro i hi
    have u:=cl i hi
    rw [tail,tail] at u
    simp only [unity,Semiring.mul_one] at u
    have h:=OrderedRing.mul_le_mul_of_nonneg_left (bx i hi) (mag_nonneg (a x))
    have h₁:=OrderedRing.mul_le_mul_of_nonneg_right xk rp
    have h₂:rad (a x*x i)≤2*D*R:=by rw [mag_mul];grind
    unfold rad at h₂ u bk ⊢;grind
  have:=l.bound a ((2+4*R)*D) (by grind) sm _ hf
  unfold rent;grind

theorem basis (cp:Supremum K) (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (dp:0<d):∃L,Basis s t x L d R:=by
  obtain ⟨v,hv⟩:=List.exists_mem_of_length_pos (show 0<s.length by omega)
  have z:=Nat.div_pos u (show 0<4*d by omega)
  have h:=enough r j u v hv
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos (show 0<(pencil t v).length by omega)
  have et:e∈t:=(Net.mem.mp he).1
  have pq:x e.a+1≤x e.b:=(r.gp e et e et).1
  have vp:=r.gr.g.vertices e et
  have sp:=scalar t x
  have one:Scalar t x unity:=⟨fun _=>0,fun _=>1,fun _ _ _=>by unfold unity;grind⟩
  have xx:Scalar t x x:=⟨fun _=>1,fun _=>0,fun _ _ _=>by grind⟩
  obtain ⟨F,c,k⟩:=key cp r j u dp
  obtain ⟨L,l⟩:=rack ((sp.fix e.a).fix e.b) (s:=s) (F:=F) (fun z hz=>k z hz.1.1) c
  have n:x∉L:=by
    intro xk
    obtain ⟨⟨_,b⟩,a⟩:=l.space _ xk
    grind
  have o:unity∉x::L:=by
    intro h
    rcases List.mem_cons.mp h with eq|h
    · rw [← eq] at pq;unfold unity at pq;grind
    have:unity (K:=K) e.b=0:=(l.space _ h).2
    unfold unity at this;grind
  refine ⟨L,List.nodup_cons.mpr ⟨o,List.nodup_cons.mpr ⟨n,l.nd⟩⟩,l.len,?_,
    l.scale,?_,fun a D=>relay vp.1 vp.2.1 pq (fun _ h=>(rad_box _ _).mpr (r.bx _ h)) l⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact xx
    exact (l.space _ h).1.1
  intro z hz
  let a:=(z e.b-z e.a)*(x e.b-x e.a)⁻¹
  let b:=z e.a-a*x e.a
  have eq:a*(x e.b-x e.a)=z e.b-z e.a:=by
    unfold a;rw [Semiring.mul_assoc,Field.inv_mul_cancel (show x e.b-x e.a≠0 by grind)];grind
  have z₀:=sp.erase (sp.erase hz xx a) one b
  obtain ⟨c,vc⟩:=l.spans _ ⟨⟨z₀,by unfold unity b;grind⟩,by unfold unity b;grind⟩
  refine ⟨overwrite (overwrite c x a) unity b,?_⟩
  intro i hi
  rw [include_head _ o,include_head _ n]
  have:=vc i hi
  unfold unity at *
  grind

end
end Array101.Harp

#print axioms Array101.Harp.basis
import ApertureCoral101
/- A conditioned scalar frame starting with the real normalized y, not a rotated or rescaled surrogate. -/
namespace Aperture101.Motion.Loggia
open Array101.Harp
open Array101.Reed (Height)
open Array101.Wave
open Aperture101.Variation (tot tc tn Mesh mesh_of pencil Tangent)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101.Germ Aperture101.Meridian Aperture101.Glint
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
open Aperture101.Net (rad rad_box)
open Aperture101.Burst (mag_mul mag_nonneg)
variable {F G : List V} {L U : List (V→K)} {h₁ h₂ f g :V→K}
  {a₁ a₂ : (V→K)→K} {P:(V→K)→Prop}

theorem signed (p₀:Space P) (g:P f) (b:∀i∈s,rad (f i)≤1) (h:p∈s) (u:f p=1 ∨ f p= -1)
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
    obtain ⟨a,c⟩:=l.spans _ ⟨p₀.erase hz g (z p*f p),by grind⟩
    refine ⟨overwrite a f (z p*f p),?_⟩
    intro i hi
    rw [include_head a ne]
    have:=c _ hi
    grind
  intro a D d k
  have v:=k p h
  rw [tail,mute a (fun _ t=>(l.space _ t).2)] at v
  have x:rad (a f)≤D:=by
    rw [rad_box] at v
    rw [rad_box]
    unfold Box at *
    rcases u with u|u
    · rw [u,Semiring.mul_one,Semiring.add_zero] at v;exact v
    rw [show a f*f p+0= -a f from by rw [u];grind] at v;grind
  have y:∀i∈s,rad (echo L a i)≤2*D:=by
    intro i hi
    have v:=k i hi
    rw [tail] at v
    have z:=OrderedRing.mul_le_mul_of_nonneg_left (b _ hi) (mag_nonneg (a f))
    have e:rad (a f*f i)≤D:=by rw [mag_mul];grind
    unfold rad at v e ⊢;grind
  intro j hj
  rw [Array101.Harp.rate]
  rcases List.mem_cons.mp hj with rfl|e
  · have:=OrderedRing.mul_le_mul_of_nonneg_right (Array101.Harp.pay K n) d
    grind
  have:=l.bound a (2*D) (by grind) y j e
  grind

theorem supplied (a:Space P) (key:Key P s F) (cap:F.length≤n)
    (hf:P f) (u:∀i∈s,rad (f i)≤1) (hp:p∈s) (b:f p=1∨f p= -1):
    ∃L,Rack s P (f::L) n:=by
  obtain ⟨G,small,y⟩:=trade a (fun z w k=>key z w k _ hp) hf (by grind)
  cases n with
  | zero=>omega
  | succ n=>
    have m:Key (fun z=>P z∧z p=0) s G:=fun z i v=>key z i.1 (y z i.1 i.2 v)
    obtain ⟨L,l⟩:=Array101.Harp.rack (a.fix p) m (show G.length≤n by omega)
    exact ⟨_,signed a hf u hp b l⟩

theorem fixed_basis (cp:Supremum K) (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (dp:0<d) (v:Height s t x y w):∃L,Basis s t x (y::L) d R:=by
  obtain ⟨e,et,zero⟩:=v.rise
  obtain ⟨p,hp,b⟩:=v.tall
  have pq:x e.a+1≤x e.b:=(r.gp e et e et).1
  have vp:=r.gr.g.vertices e et
  have sp:=scalar t x
  have one:Scalar t x unity:=⟨fun _=>0,fun _=>1,fun _ _ _=>by unfold unity;grind⟩
  have xx:Scalar t x x:=⟨fun _=>1,fun _=>0,fun _ _ _=>by grind⟩
  obtain ⟨F,c,k⟩:=key cp r j u dp
  have yy:Scalar t x y:=⟨fun e=>(w e).1,fun e=>(w e).2,fun e m i=>r.sh e m _ (Meridian.chosen i e)⟩
  have l₁:y e.a=0:=by simpa [zero,Semiring.zero_mul,Semiring.add_zero,name] using r.sh e et _ (Meridian.chosen .A e)
  have l₂:y e.b=0:=by simpa [zero,Semiring.zero_mul,Semiring.add_zero,name] using r.sh e et _ (Meridian.chosen .B e)
  obtain ⟨L,l⟩:=supplied ((sp.fix e.a).fix e.b) (s:=s) (F:=F) (fun z hz=>k z hz.1.1) c
    ⟨⟨yy,l₁⟩,l₂⟩ (fun _ h=>(rad_box _ _).mpr (v.small _ h)) hp b
  have n:x∉y::L:=by
    intro xk
    obtain ⟨⟨_,b⟩,a⟩:=l.space _ xk
    grind
  have o:unity∉x::y::L:=by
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


theorem frame_y (cp:Supremum K) (r:Raw s t x y w R) (j:Strong s t d)
    (u:4*d≤s.length) (dp:0<d) (v:Height s t x y w):
    ∃m:Nat,m+1≤4096*d ∧ ∃X:V→Fin (m+1+1)→K,
      Frame s t x X d R ∧ ∀p,X p (Fin.succ 0)=y p:=by
  obtain ⟨L,h⟩:=fixed_basis cp r j u dp v
  exact ⟨L.length,h.len,chart (x::y::L),h.framed,fun _=>rfl⟩
end
end Aperture101.Motion.Loggia

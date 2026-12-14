import RipplePulse101
namespace Array101.Ripple
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}

open Array101.Reed

open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

open Variation (tot tc tn nn mono same single parseval bessel rms)
variable {p:V} {F:List V} {v₁' v₂:V→K} {Ψ:(V→K)→Prop} {C:K}
  {W₀:List (V→K)} {z₃:V→K}

variable {v₁:V→K}

def Space (Ψ:(V→K)→Prop) :Prop:=
  Ψ (fun _=>0) ∧ ∀v, Ψ v → ∀w, Ψ w → ∀c:K, Ψ (fun p=>v p+c*w p)

def pair (s:List V) (v w:V→K):K:=tot s (fun p=>v p*w p)

structure Pack (s:List V) (Ψ:(V→K)→Prop) (W:List (V→K)):Prop where
  nd:W.Nodup
  sub:∀v∈W,Ψ v
  perp:∀v∈W,∀u∈W,pair s v u=if u=v then 1 else 0

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem Pack.small (p:Pack s Ψ W₀) {W₁:List (V→K)} (h:W₁.Sublist W₀):
    Pack s Ψ W₁:=
  ⟨p.nd.sublist h,fun _ i=>p.sub _ (h.subset i),
    fun _ i _ j=>p.perp _ (h.subset i) _ (h.subset j)⟩

theorem Pack.blend (p:Pack s Ψ W₀) (h:Space Ψ) (c:(V→K)→K):
    Ψ (fun i=>tot W₀ (fun v=>c v*v i)):=by
  induction W₀ with
  | nil=>exact h.1
  | cons a r ih=>
    have k:=h.2 _ (ih (p.small (List.sublist_cons_self _ _))) _ (p.sub a List.mem_cons_self) (c a)
    rw [show (fun i=>tot (a::r) (fun v=>c v*v i))=
      (fun i=>tot r (fun v=>c v*v i)+c a*a i) by funext i;rw [tc];grind]
    exact k

theorem Pack.orth (p:Pack s Ψ W₀):Variation.Orthogonal s W₀ (fun _=>1) id:=by
  intro a ha b hb
  simp only [id_eq,Semiring.one_mul]
  exact p.perp _ ha _ hb

theorem pair_symm (s:List V) (v w:V→K):pair s v w=pair s w v:=
  same fun _ _=>by grind

theorem pair_plus (s:List V) (u v w:V→K) (c:K):
    pair s (fun i=>u i+c*v i) w=pair s u w+c*pair s v w:=by
  unfold pair
  rw [←Variation.distribute,←Variation.plus]
  apply same;intros;grind

theorem pair_mono (s:List V) (v w:V→K) (c:K):
    pair s (fun i=>c*v i) w=c*pair s v w:=by
  unfold pair;rw [←Variation.distribute];apply same;intros;grind

theorem Pack.damp (p:Pack s Ψ W₀) (h:Space Ψ) (m:Ψ v₁) (i:V)
    (f:∀z∈W₀,z i=0):
    ∃z, Ψ z ∧ z i=v₁ i ∧ ∀v∈W₀,pair s z v=0:=by
  induction W₀ with
  | nil=>exact ⟨v₁,m,rfl,by simp⟩
  | cons a r ih=>
    obtain ⟨z,mz,eq,op⟩:=ih (p.small (List.sublist_cons_self _ _)) (fun _ t=>f _ (List.mem_cons_of_mem _ t))
    have mp:=p.sub a List.mem_cons_self
    refine ⟨_,h.2 z mz a mp (-pair s z a),?_,?_⟩
    · rw [eq,f _ List.mem_cons_self];grind
    intro v hv
    rw [pair_plus,p.perp a List.mem_cons_self v hv]
    rcases List.mem_cons.mp hv with e|e
    · subst v;grind
    · have :=(List.nodup_cons.mp p.nd).1;rw [op _ e,if_neg (show v≠a by grind)];grind
end

theorem Pack.adjoin (p:Pack s Ψ W₀) (h:Space Ψ) (cp:Supremum K) (m:Ψ v₁) (i:V)
    (t:i∈s) (a:v₁ i≠0) (f:∀z∈W₀,z i=0):
    ∃z, Pack s Ψ (z::W₀):=by
  obtain ⟨z,mz,e,op⟩:=p.damp h m i f
  have k:=single (f:=fun j=>z j*z j)
    (fun j _=>by have := OrderedRing.sq_nonneg (a:=z j);grind) t
  have nz:0<pair s z z:=by
    apply Std.lt_of_lt_of_le _ k
    rw [e]
    by_cases l:0<v₁ i
    · exact OrderedRing.mul_pos l l
    have q: v₁ i<0:=by grind
    have:=OrderedRing.mul_pos (show 0< -v₁ i by grind) (show 0< -v₁ i by grind)
    grind
  obtain ⟨c,hc⟩:=rms cp nz
  let u:=fun j=>c*z j
  have m₁:Ψ u:=by
    have a:=h.2 _ h.1 _ mz c
    rw [show u=(fun j=>0+c*z j) by unfold u;funext;grind]; exact a
  have b:pair s u u=1:=by
    unfold u;rw [pair_mono,pair_symm,pair_mono,←Semiring.mul_assoc,hc]
  have q (v) (hv:v∈W₀):pair s u v=0:=by
    unfold u;rw [pair_mono,op _ hv];grind
  have ne:u∉W₀:=by intro h;have :=q _ h;grind
  refine ⟨u,List.nodup_cons.mpr ⟨ne,p.nd⟩,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|j
    · exact m₁
    exact p.sub _ j
  intro v hv w hw
  rcases List.mem_cons.mp hv with rfl|j
  · rcases List.mem_cons.mp hw with rfl|j
    · rw [if_pos rfl];exact b
    · rw [q _ j,if_neg (by grind)]
  rcases List.mem_cons.mp hw with rfl|k
  · rw [pair_symm,q _ j,if_neg (by grind)]
  exact p.perp _ j _ k
end
end Array101.Ripple
#print axioms Array101.Ripple.Pack.adjoin
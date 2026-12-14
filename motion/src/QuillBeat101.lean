import QuillPulse101
namespace Array101.Quill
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
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {S:Quad V→K×K×K}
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

  {W₀:List (V→K)} {z₃ v₁:V→K}
open CapVal101 (attends)
open Meridian (role_distinct)
open Wave (singlemem)
open Ripple (tot_cut Space Pack widenSpace amplify)

theorem rank (p:Pack s Ψ W₀) (h:Space Ψ) (r:Raw s T x y w R)
    (g:Strong s T d) (ns:2≤s.length)
    (u:Sample s T x Ψ ε) (ep:0<ε) (ev:ε*(32*R^2+8*R+4)=1):
    (W₀.length:K)*ε^2≤(↑(2*d):K):=by
  have a:=p.orth
  have b:=bessel (d:=(s.length:K)*ε^2) (h:=fun _=>(↑(2*d):K)) a
    (fun _ _=>OrderedRing.natCast_nonneg) (fun c i hi=>by
      have j:=leverage r g ns u ep ev _ (p.blend h c) i hi
      rw [←parseval p.nd a c]
      simp only [id_eq,Semiring.one_mul]
      exact j)
  rw [Variation.const] at b
  apply Variation.drop_right (show (0:K)<(s.length:K) by have:=Net.cast1 (F:=K) (j:=s.length) (by omega);grind)
  grind

theorem Sample.widen (h:Sample s T x Ψ δ) (v:δ≤ε):Sample s T x Ψ ε:=by
  intro z m c cp b
  obtain ⟨S,a⟩:=h z m c cp b
  exact ⟨S,a.widen (OrderedRing.mul_le_mul_of_nonneg_left v cp)⟩

theorem Sample.larger (h:Sample s T x Ψ ε) (l:Soft T x z₂ S δ)
    (cm:∀j∈s,Box 1 (z₂ j)) (pi:p∈s) (u:1≤rad (z₂ p)) (f:∀v,Ψ v→v p=0)
    (dp:0≤δ):Sample s T x (widenSpace Ψ z₂) (ε+ε+δ):=by
  rintro _ ⟨v,m,c,rfl⟩ b bp k
  have a:Box b (v p+c*z₂ p):=k p pi
  rw [f _ m,show (0:K)+c*z₂ p=c*z₂ p by grind,←rad_box,mag_mul] at a
  have q:rad c≤b:=by
    have :=OrderedRing.mul_le_mul_of_nonneg_left u (mag_nonneg c)
    grind
  have b₁ (j) (t:j∈s):Box (b+b) (v j):=by
    have u:=(rad_box _ _).mp (product q ((rad_box _ _).mpr (cm _ t)))
    have w:=k _ t
    unfold Box at *;grind
  obtain ⟨S',j⟩:=h v m (b+b) (by grind) b₁
  exact ⟨_,(j.add (l.smul c)).widen (by
    have :=OrderedRing.mul_le_mul_of_nonneg_right q dp;grind)⟩

def Pins (s:List V) (T:List (Quad V)) (x:V→K) (F:List V) (δ:K):Prop:=
  ∀z S,Soft T x z S δ → (∀p∈s,Box 1 (z p)) → (∃p∈s,1≤rad (z p)) →
    ∃p∈F,¬Box δ (z p)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Pins.smaller' {f g:List V} (h:f⊆g) (p:Pins s T x f δ):Pins s T x g δ:=by
  intro z S m n u
  obtain ⟨j,jf,v⟩:=p z S m n u
  exact ⟨j,h jf,v⟩

theorem witness (h:¬Pins s T x F δ) (dp:0<δ) (d₀:δ<1):
    ∃z S,Soft T x z S (δ+δ) ∧ (∀p∈s,Box 1 (z p)) ∧ (∀p∈F,z p=0) ∧ ∃p∈s,1≤rad (z p):=by
  apply Classical.byContradiction
  intro n
  apply h
  intro z S u l m
  apply Classical.byContradiction
  intro a
  have b (p) (hp:p∈F):Box δ (z p):=Classical.byContradiction fun t=>a ⟨p,hp,t⟩
  obtain ⟨p,ps,k⟩:=m
  have np:p∉F:=fun j=>by have :=(rad_box _ _).mpr (b _ j);grind
  let Z:=fun p=>if p∈F then (0:K) else z p
  refine n ⟨Z,S,?_,?_,fun p hp=>by simp [Z,hp],p,ps,by simpa [Z,np] using k⟩
  · intro e he i
    have r:=u _ he i
    by_cases t:name i e∈F
    · have d:=b _ t
      rw [show Z (name i e)=0 by simp [Z,t]]
      unfold Box at *;grind
    simpa [Z,t] using r.widen (show δ≤δ+δ by grind)
  intro q hq
  unfold Z
  split
  · unfold Box;grind
  exact l _ hq

theorem larger_pack (h:¬Pins s T x F δ) (dp:0<δ) (d₀:δ<1)
    (cp:Supremum K) (k:Nat)
    (ih:∀p∈s,∃Ψ W,Space Ψ ∧ Pack s Ψ W ∧ W.length=k ∧
      Sample s T x Ψ ((4:K)^k*δ) ∧ ∀v,Ψ v→∀i∈p::F,v i=0):
    ∃Ψ W,Space Ψ ∧ Pack s Ψ W ∧ W.length=k+1 ∧
      Sample s T x Ψ ((4:K)^(k+1)*δ) ∧ ∀v,Ψ v→∀i∈F,v i=0:=by
  obtain ⟨z,S,u,l,b,p,ps,zp⟩:=witness h dp d₀
  obtain ⟨Ψ,W,t,r,j,a,k₀⟩:=ih p ps
  obtain ⟨t',e,m⟩:=Space.larger t z
  have f (v) (hv:Ψ v):v p=0:=k₀ v hv p List.mem_cons_self
  have r₁:Pack s (widenSpace Ψ z) W:=⟨r.nd,fun _ h=>e _ (r.sub _ h),r.perp⟩
  have zz:z p≠0:=fun e=>by rw [e] at zp;unfold rad at zp;grind
  obtain ⟨v,t₁⟩:=r₁.adjoin t' cp m p ps zz (fun a b=>f _ (r.sub a b))
  refine ⟨_,v::W,t',t₁,by simp [j],?_,?_⟩
  · apply (a.larger u l ps zp f (by grind)).widen
    have :=amplify dp k
    rw [Semiring.pow_succ];grind
  rintro _ ⟨v,u,c,rfl⟩ i hi
  change v i+c*z i=0
  rw [k₀ v u i (List.mem_cons_of_mem _ hi),b _ hi]
  grind

theorem chain (dp:0<δ) (d₀:δ<1) (cp:Supremum K)
    (h:∀f:List V,f⊆s→f.length<m→¬Pins s T x f δ)
    (k:Nat) (fs:F⊆s) (sz:F.length+k≤m):
    ∃Ψ W,Space Ψ ∧ Pack s Ψ W ∧ W.length=k ∧
      Sample s T x Ψ ((4:K)^k*δ) ∧ ∀v,Ψ v→∀i∈F,v i=0:=by
  induction k generalizing F with
  | zero=>
    let Ψ:=fun v:V→K=>∀i,v i=0
    refine ⟨Ψ,[],⟨fun _=>rfl,?_⟩,⟨by simp,by simp,by simp⟩,rfl,?_,fun v h i _=>h i⟩
    · intro v a w b c i
      change v i+c*w i=0
      rw [a i,b i];grind
    intro z hz c c₀ _
    refine ⟨fun _=>(0,0,0),?_⟩
    intro e _ i
    have:=OrderedRing.mul_nonneg c₀ (Std.le_of_lt dp)
    rw [hz _];unfold Box eval;grind
  | succ k ih=>
    apply larger_pack (h _ fs (by omega)) dp d₀ cp k
    intro p ps; exact ih (by simp [List.cons_subset,ps,fs]) (by simp only [List.length_cons];omega)
end
end Array101.Quill
#print axioms Array101.Quill.chain
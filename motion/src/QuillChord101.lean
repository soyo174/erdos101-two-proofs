import QuillBeat101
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

theorem trace_bound (cp:Supremum K) (r:Raw s T x y w R) (g:Strong s T d)
    (ns:2≤s.length) (dp:0<δ) (d₀:δ<1)
    (e:0<ε) (ev:ε*(32*R^2+8*R+4)=1)
    (ed:(4:K)^m*δ≤ε) (mp:(↑(2*d):K)<(m:K)*ε^2):
    ∃F:List V,F⊆s ∧ F.length<m ∧ Pins s T x F δ:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨Ψ,W,a,b,l,t,_⟩:=chain (m:=m) (F:=[]) dp d₀ cp
    (fun f h k z=>no ⟨f,h,k,z⟩) m (by simp) (by simp)
  have q:=rank b a r g ns (t.widen ed) e ev
  rw [l] at q
  exact Std.not_lt.mpr q mp

theorem stabilize (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R):
    ∃m:Nat,∃δ:K,0<δ ∧
    ∀{s:List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      2≤s.length→Raw s T x y w R→Strong s T d→
      ∃F:List V,F⊆s ∧ F.length<m ∧ Pins s T x F δ:=by
  have sq:=OrderedRing.sq_nonneg (a:=R)
  obtain ⟨ε,ep,ev⟩:=scale_down (w:=32*R^2+8*R+4) (by grind) (show (0:K)<1 by grind)
  obtain ⟨m,t⟩:=arch cp ((↑(2*d):K)*(32*R^2+8*R+4)^2)
  have b:=OrderedRing.mul_lt_mul_of_pos_right t (show 0<ε^2 by have:=OrderedRing.mul_pos ep ep;grind)
  have mp:(↑(2*d):K)<(m:K)*ε^2:=by
    rw [show (↑(2*d):K)*(32*R^2+8*R+4)^2*ε^2=(↑(2*d):K) by
      rw [show (↑(2*d):K)*(32*R^2+8*R+4)^2*ε^2=(↑(2*d):K)*(ε*(32*R^2+8*R+4))^2 by grind,ev];grind] at b
    exact b
  have p:0<(4:K)^m:=by
    have :=amplify (show (0:K)<1 by grind) m;grind
  obtain ⟨δ,h,k⟩:=scale_down p ep
  have q:δ<1:=by
    have a:=amplify h m
    have b:=OrderedRing.mul_le_mul_of_nonneg_left rp (Std.le_of_lt ep)
    have c:=OrderedRing.mul_nonneg (Std.le_of_lt ep) sq
    grind
  exact ⟨m,δ,h,fun n r g=>trace_bound cp r g n h q ep ev (by grind) mp⟩

theorem Pins.control (q:Pins s T x F δ) (a:0≤δ) (k:C*δ=1) (c:0<C)
    (l:Soft T x z₂ S η) (p:0≤η) (near:∀j∈F,Box η (z₂ j)):
    ∀j∈s,Box (C*η) (z₂ j):=by
  obtain ⟨b,bp,m,o⟩:=extreme z₂ s
  suffices b≤C*η from fun i hi=>(m _ hi).widen this
  apply Std.not_lt.mp
  intro t
  have b₀:0<b:=Std.lt_of_le_of_lt (OrderedRing.mul_nonneg (Std.le_of_lt c) p) t
  obtain ⟨z,zp,zb⟩:=scale_down b₀ (show (0:K)<1 by grind)
  have rz:rad z=z:=by unfold rad;grind
  have h:rad z*η≤δ:=by
    rw [rz]
    have v:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt t) a
    have u:=OrderedRing.mul_le_mul_of_nonneg_left v (Std.le_of_lt zp)
    rw [show z*(δ*b)=δ by grind,show z*(δ*(C*η))=z*η by grind] at u
    exact u
  have b₁ (j) (t:j∈s):Box 1 (z*z₂ j):=by
    rw [←rad_box,←zb];exact product (show rad z≤z by grind) ((rad_box _ _).mpr (m _ t))
  rcases o with e|⟨j,hj,ej⟩
  · grind
  obtain ⟨i,fi,e⟩:=q _ _ ((l.smul z).widen h) b₁
    ⟨j,hj,by change 1≤rad (z*z₂ j);rcases ej with j|j <;> rw [j] <;> unfold rad <;> grind⟩
  exact e ((rad_box _ _).mp (Std.le_trans (product (Std.le_refl _) ((rad_box _ _).mpr (near _ fi))) h))

theorem anchors (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R):
    ∃m:Nat,∃C:K,0<C ∧
    ∀{s:List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      2≤s.length→Raw s T x y w R→Strong s T d→
      ∃F:List V,F⊆s ∧ F.length<m ∧
       ∀{z:V→K} {S:Quad V→K×K×K} {η:K},Soft T x z S η→0≤η→
        (∀j∈F,Box η (z j))→∀j∈s,Box (C*η) (z j):=by
  obtain ⟨m,δ,d₀,k⟩:=stabilize (V:=V) cp R d rp
  obtain ⟨C,c,e⟩:=scale_down d₀ (show (0:K)<1 by grind)
  refine ⟨m,C,c,?_⟩
  intro s T x y w n r g
  obtain ⟨F,h,u,q⟩:=k n r g
  exact ⟨F,h,u,fun l p=>q.control (Std.le_of_lt d₀) e c l p⟩
end
end Array101.Quill
#print axioms Array101.Quill.anchors
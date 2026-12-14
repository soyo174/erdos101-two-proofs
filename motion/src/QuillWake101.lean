import QuillArc101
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


open Array101.Swift
variable {σ₀ τ₀ σ₁ τ₁:Quad V→K} {Y Z:V→K}

theorem different (g:Raw s T x y w R) (t:e∈T):diverse (fun i=>x (name i e)):=by
  intro i j h b
  have k:=Wave.rad_delta g.gp h t
  dsimp only at b
  rw [b] at k;unfold rad at k;grind

def Calm (T:List (Quad V)) (x:V→K) (D:Pen K):Prop:=
  ∀e∈T,D (Pendulum.cross (fun i=>x (name i e)))=0

theorem motion (g:Raw s T x y w R) (D:Pen K):
    Calm T x D ↔ Quadric T x (fun p=>D (x p)):=by
  constructor
  · intro h
    have s(e:Quad V):∃q:K×K×K,e∈T→∀i:Role, D (x (name i e))=eval q (x (name i e)):=by
      by_cases t:e∈T
      · obtain ⟨q,f⟩:=(curve_iff D (different g t)).mp (h e t)
        exact ⟨q,fun _=>f⟩
      exact ⟨(0,0,0),fun v=>(t v).elim⟩
    exact ⟨fun e=>(s e).choose,fun e h=>(s e).choose_spec h⟩
  rintro ⟨S,u⟩ e t
  exact (curve_iff D (different g t)).mpr ⟨_,u _ t⟩

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem square (u:Lift T x Y σ₀ τ₀) (v:Lift T x Z σ₁ τ₁):Quadric T x (fun p=>Y p*Z p):=by
  refine ⟨fun e=>(σ₀ e*σ₁ e,τ₀ e*σ₁ e+σ₀ e*τ₁ e,τ₀ e*τ₁ e),?_⟩
  intro e h i
  dsimp only
  rw [u e h i,v e h i]
  unfold eval;dsimp only;grind

theorem Quadric.differentiate {D:Pen K} (q:Quadric T x (fun p=>D (x p)))
    (u:Lift T x Y σ₀ τ₀):Quadric T x (fun p=>D (Y p)):=by
  obtain ⟨S,g⟩:=q
  dsimp only at g
  refine ⟨fun e=>(σ₀ e*(S e).1,σ₀ e*(S e).2.1+D (σ₀ e),σ₀ e*(S e).2.2+D (τ₀ e)),?_⟩
  intro e h i
  dsimp only
  rw [D.along (u _ h i),g _ h i]
  unfold eval;dsimp only;grind

theorem Quadric.wedge {D:Pen K} (q:Quadric T x (fun p=>D (x p)))
    (u:Lift T x Y σ₀ τ₀) (v:Lift T x Z σ₁ τ₁):
    Quadric T x (fun p=>Y p*D (Z p)-Z p*D (Y p)):=by
  obtain ⟨S,g⟩:=q
  dsimp only at g
  let l:=fun e=>τ₀ e*σ₁ e-τ₁ e*σ₀ e
  refine ⟨fun e=>(l e*(S e).1+σ₀ e*D (σ₁ e)-σ₁ e*D (σ₀ e),
    l e*(S e).2.1+τ₀ e*D (σ₁ e)-τ₁ e*D (σ₀ e)+σ₀ e*D (τ₁ e)-σ₁ e*D (τ₀ e),
    l e*(S e).2.2+τ₀ e*D (τ₁ e)-τ₁ e*D (τ₀ e)),?_⟩
  intro e h i
  dsimp only
  rw [D.along (u _ h i),D.along (v _ h i),g _ h i,u _ h i,v _ h i]
  unfold eval l;dsimp only;grind

theorem Quadric.plus (q:Quadric T x Y) (p:Quadric T x Z) (a:K):
    Quadric T x (fun i=>Y i+a*Z i):=by
  obtain ⟨S,g⟩:=q
  obtain ⟨A,f⟩:=p
  refine ⟨fun e=>((S e).1+a*(A e).1,(S e).2.1+a*(A e).2.1,(S e).2.2+a*(A e).2.2),?_⟩
  intro e h i
  dsimp only
  rw [g _ h i,f _ h i]
  unfold eval;dsimp only;grind

end

end
end Array101.Quill
#print axioms Array101.Quill.Quadric.wedge
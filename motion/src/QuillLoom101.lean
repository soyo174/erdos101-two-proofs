import QuillWake101
import QuillChord101
import ApertureScaffold101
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
open Array101.Harp (Key Scalar)
variable {Y Z:V→K}

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem scalar_quad (m:Scalar T x Y):Quadric T x Y:=by
  obtain ⟨S,L,a⟩:=m
  refine ⟨fun e=>(0,S e,L e),?_⟩
  intro e h i
  rw [a e h i];unfold eval;dsimp only;grind

theorem radial_quad (m:Scalar T x Y) (n:Scalar T x Z):
    Quadric T x (fun p=>Y p+x p*Z p):=by
  obtain ⟨S,L,a⟩:=m
  obtain ⟨W,H,b⟩:=n
  refine ⟨fun e=>(W e,S e+H e,L e),?_⟩
  intro e h i;dsimp only
  rw [a e h i,b e h i];unfold eval;dsimp only;grind

theorem Key_agree (k:Key (Quadric T x) s F) (q:Quadric T x Y)
    (p:Quadric T x Z) (m:∀i∈F,Y i=Z i):∀i∈s,Y i=Z i:=by
  have r:=k _ (q.plus p (-1)) (fun i t=>by rw [m _ t];grind)
  intro i t
  have y:Y i+(-1)*Z i=0:=r _ t
  grind

def pass (F:List V) (T:List (Quad V)) (x U:V→K):Prop:=
  ∃Y Z:V→K,Scalar T x Y ∧ Scalar T x Z ∧ ∀i∈F,U i=Y i+x i*Z i

end

theorem closed_proof (a:Raw s T x y w R) (k:Key (Quadric T x) s F)
    (D:Pen K) (c:Calm T x D): pass F T x (fun p=>D (x p)) ↔
    unrolled T x y (fun p=>D (x p)) (fun p=>D (y p)):=by
  constructor
  · rintro ⟨Y,Z,v,t,l⟩
    have m:=Key_agree k ((motion a D).mp c) (radial_quad v t) l
    refine ⟨Z,t,?_,?_⟩
    · obtain ⟨σ,τ,u⟩:=v
      refine ⟨σ,τ,?_⟩
      intro e h i
      have g:D (x (name i e))=Y (name i e)+x (name i e)*Z (name i e):=
        m _ (Meadow.seen a h i)
      have:=u e h i;dsimp only;grind
    obtain ⟨σ,τ,u⟩:=v
    obtain ⟨ρ,α,b⟩:=t
    refine ⟨fun e=>D (w e).1+(w e).1*σ e-(w e).2*ρ e,
      fun e=>D (w e).2+(w e).1*τ e-(w e).2*α e,?_⟩
    intro e h i
    have g:D (x (name i e))=Y (name i e)+x (name i e)*Z (name i e):=
      m _ (Meadow.seen a h i)
    have q:=lift_y a e h i
    dsimp only at q ⊢
    rw [D.along q,q,g,u e h i,b e h i]
    grind
  rintro ⟨Z,t,p,_⟩
  exact ⟨_,Z,p,t,fun i _=>by dsimp;grind⟩

theorem common (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R):
    ∃m:Nat,∀{s:List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      2≤s.length→Raw s T x y w R→Strong s T d→
      ∃F:List V,F⊆s ∧ F.length<m ∧ Key (Quadric T x) s F ∧
      ∀D:Pen K,Calm T x D→
        (pass F T x (fun p=>D (x p)) ↔ unrolled T x y (fun p=>D (x p)) (fun p=>D (y p))) ∧
        (pass F T x (fun p=>D (x p))→∀i z,Route T x (fun p=>D (x p)) i i z→z=0):=by
  obtain ⟨m,C,_,h⟩:=anchors (V:=V) cp R d rp
  refine ⟨m,?_⟩
  intro s T x y w n raw g
  obtain ⟨F,u,q,l⟩:=h n raw g
  have k:Key (Quadric T x) s F:=by
    intro z u d
    obtain ⟨S,a⟩:=u.soft
    have j:=l a (Std.le_refl _) (fun i t=>by rw [d _ t];unfold Box;grind)
    intro i t
    have f:=j _ t;unfold Box at f;grind
  refine ⟨F,u,q,k,?_⟩
  intro D c
  have n:=closed_proof raw k D c
  exact ⟨n,fun p _ _ u=>(n.mp p).closed u⟩

end
end Array101.Quill
#print axioms Array101.Quill.common
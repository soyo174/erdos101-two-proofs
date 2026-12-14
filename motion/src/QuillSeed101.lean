import RippleChord101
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


def eval (a:K×K×K) (x:K):K:=a.1*x^2+a.2.1*x+a.2.2

def Soft (t:List (Quad V)) (x z:V→K) (S:Quad V→K×K×K) (δ:K):Prop:=
  ∀e∈t,∀i:Role,Box δ (z (name i e)-eval (S e) (x (name i e)))

def Quadric (t:List (Quad V)) (x z:V→K):Prop:=
  ∃S:Quad V→K×K×K,∀e∈t,∀i:Role,z (name i e)=eval (S e) (x (name i e))

theorem Quadric.soft (u:Quadric T x z₂):∃S,Soft T x z₂ S 0:=by
  obtain ⟨S,v⟩:=u
  refine ⟨S,fun e he i=>?_⟩
  rw [v e he i];unfold Box;grind

theorem Soft.widen (l:Soft T x z₂ S δ) (d:δ≤δ₀):Soft T x z₂ S δ₀:=
  fun _ h i=>(l _ h i).widen d

theorem Soft.smul (u:Soft T x z₂ S δ) (c:K):
    Soft T x (fun p=>c*z₂ p) (fun e=>(c*(S e).1,c*(S e).2.1,c*(S e).2.2)) (rad c*δ):=by
  intro e he i
  have h:=product (Std.le_refl (rad c)) ((rad_box _ _).mpr (u e he i))
  rw [rad_box] at h
  dsimp only;unfold Box eval at *;grind

theorem Soft.add {S':Quad V→K×K×K} (u:Soft T x z₂ S δ) (v:Soft T x z₃ S' ε):
    Soft T x (fun p=>z₂ p+z₃ p)
      (fun e=>((S e).1+(S' e).1,(S e).2.1+(S' e).2.1,(S e).2.2+(S' e).2.2)) (δ+ε):=by
  intro e he i
  have h:=Reed.plus ((rad_box _ _).mpr (u e he i)) ((rad_box _ _).mpr (v e he i))
  rw [rad_box] at h
  dsimp only;unfold Box eval at *;grind

theorem three (i:Role):∃a b c:Role,a≠b ∧ a≠c ∧ b≠c ∧ a≠i ∧ b≠i ∧ c≠i:=by
  cases i with
  | A=>exact ⟨.B,.C,.D,by simp⟩
  | B=>exact ⟨.A,.C,.D,by simp⟩
  | C=>exact ⟨.A,.B,.D,by simp⟩
  | D=>exact ⟨.A,.B,.C,by simp⟩

theorem Soft.neighbor (q:Raw s T x y w R) (l:Soft T x z₂ S δ) (he:e∈T)
    (ep:0<ε) (ev:ε*(32*R^2+8*R+4)=1) (ed:δ≤ε) (u₀:1≤rad (z₂ (name i e))):
    ∃k:Role,k≠i ∧ ¬Box ε (z₂ (name k e)):=by
  apply Classical.byContradiction
  intro h
  let v:=fun p=>eval (S e) (x p)
  have t (k:Role) (n:k≠i):rad (v (name k e))≤2*ε:=by
    have a:Box ε (z₂ (name k e)):=Classical.byContradiction fun g=>h ⟨k,n,g⟩
    have b:=l e he k
    change Box δ (z₂ (name k e)-v (name k e)) at b
    rw [rad_box];unfold Box at *;grind
  obtain ⟨a,b,c,ab,ac,bc,ai,bi,ci⟩:=three i
  let r:=fun p=>(S e).1*x p+((S e).1*x (name c e)+(S e).2.1)
  have dr(p):v p-v (name c e)=r p*(x p-x (name c e)):=by unfold r v eval;grind
  have u(k:Role) (z:k≠c) (n:k≠i):rad (r (name k e))≤4*ε:=by
    have j:=diff (t _ n) (t _ ci)
    rw [dr,mag_mul] at j
    have :=OrderedRing.mul_le_mul_of_nonneg_left (Wave.rad_delta q.gp z he) (mag_nonneg (r (name k e)))
    grind
  have j:=Wave.BigNear (q.restrict (List.singleton_sublist.mpr he))
    (show Lift [e] x r (fun _=>(S e).1) (fun _=>(S e).1*x (name c e)+(S e).2.1)
      from fun _ _ _=>rfl) List.mem_cons_self ab (u _ bc bi) (u _ ac ai) i
  have j₁:=product j (z_link q (lift_y q) he c i).2
  rw [←dr,rad_box] at j₁
  have j₂:=(rad_box _ _).mp (t _ ci)
  have b₀:=l e he i
  change Box δ (z₂ (name i e)-v (name i e)) at b₀
  unfold rad at u₀;unfold Box at *
  grind


end
end Array101.Quill
#print axioms Array101.Quill.Soft.neighbor
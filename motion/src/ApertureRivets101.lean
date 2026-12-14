import ApertureLanyard101
/- One additional normalized near column is uniformly conditioned jointly with the physical coordinates. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}


open Slurry (mix load collapse)
variable {F₁:List (Mode V K)} {l₀:Sheet V K}

open Array101.Reed (room bounded arm)
open Slurry (Across Locked)

variable {Z:V→K} {A:Quad V→K×K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem trivial_affine (g:Raw s t X Y W R) (a b c:K):
    Lift t X (fun p=>a+b*X p+c*Y p)
      (fun e=>b+c*(W e).1) (fun e=>a+c*(W e).2):=by
  intro e n i
  have h:=g.sh e n (name i e) (by cases i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert])
  grind

theorem Clear.lock (g:Raw s t X Y W R) (h:Clear s t X Z)
    (a b c d M:K) (v:∀i∈s,rad (a+b*X i+c*Y i+d*Z i)≤M):
    rad d≤2*M:=by
  obtain ⟨i,m,p⟩:=h _ _ _ (trivial_affine g (-a*d⁻¹) (-b*d⁻¹) (-c*d⁻¹))
  have u:=v i m
  by_cases l:d=0
  · have o:=mag_nonneg (a+b*X i+c*Y i+d*Z i)
    unfold rad at *
    split <;> grind
  have w:=Field.inv_mul_cancel l
  have o:0<rad d:=by unfold rad;split <;>grind
  have f:=OrderedRing.mul_pos o (show 0<2*rad
    (Z i-(-a*d⁻¹+ -b*d⁻¹*X i+ -c*d⁻¹*Y i))-1 by grind)
  have m:rad d*rad (Z i-(-a*d⁻¹+ -b*d⁻¹*X i+ -c*d⁻¹*Y i))=
      rad (a+b*X i+c*Y i+d*Z i):=by
    rw [←mag_mul]
    congr 1
    grind
  grind

theorem Clear.locked (g:Raw s t X Y W R) (h:Clear s t X Z):
    Locked (q₀:=1) s X Y (fun p _=>Z p) 2:=by
  intro a b c w m v
  cases w with
  | nil=>
    have i:=h _ _ _ (trivial_affine g 0 0 0)
    obtain ⟨i,j,_⟩:=i
    have q:=v i j
    have z:=mag_nonneg (Slurry.curve X Y (fun p=>tones (q₀:=1) (fun _=>Z p)) a b c [] i)
    simp only [load]
    grind
  | cons d w=>
    have q:∀i∈s,rad (a+b*X i+c*Y i+d*Z i)≤m:=by
      intro i j
      have r:=v i j
      simp only [Slurry.curve,show tones (q₀:=1) (fun _=>Z i)=[Z i] from rfl] at r
      rw [Slurry.mix,show Slurry.mix w []=0 by cases w <;>rfl] at r
      grind
    have f:=h.lock g a b c d m q
    simp only [load]
    grind


def couplet (k:Nat) (X:V→K) (W A:Quad V→K×K) (e:Quad V):List K:=
  [X (pick k .C e),X (pick k .B e),X (pick k .A e),(W e).1,(W e).2,(A e).2,(A e).1]

def Escapes (s:List V) (t:List (Quad V)) (X:V→K) (W A:Quad V→K×K)
    (k m D:Nat) (ε:K) : Prop:=
  ∀F:ChartCoef K,presented (ilist m 7) F→
    D*count t (fun e=>Box ε (script m F (couplet k X W A e)))<s.length^2

theorem Clear.jump (o:∀F:ChartCoef K,presented (ilist m (5+2*1)) F→
      Across V J D k 1 m N (Array101.Reed.room R 1) 2 ε F)
    (g:Raw s t X Y W R) (j:Strong s t J) (h:Height s t X Y W)
    (r:1≤R) (n:N≤s.length)
    (a:0<c) (l:c≤1) (b:2*c≤ε) (u:Stock s U₀)
    (v:∀i∈s,rad (Z i)≤1) (w:Clear s t X Z) (d:Soft t X Z A (2*c))
    (q:compatible t X (fun p=>c*U₀ p) Z W A):
    Escapes s t X W A k m D ε:=by
  have m:∀i∈s,Array101.Reed.low (fun p=>c*U₀ p) Z 1 i:=by
    intro i y
    refine ⟨(rad_box _ _).mp ?_,(rad_box _ _).mp (v i y)⟩
    have e:rad c≤1:=by unfold rad;split <;>grind
    have x:=product e (u.1 i y)
    rwa [Semiring.one_mul] at x
  have p:=arm g h q r (show (1:K)≤1 from Std.le_refl _) m
  have w₀:Slurry.Family t X (List.finRange (1+1+1)) (fun i _=>Z i)
      (fun e _=>(A e).1) (fun e _=>(A e).2) (Array101.Reed.room R 1) ε:=by
    constructor
    · intro i _ e y l
      exact (d e y l).widen b
    · exact fun _ _=>p.vel
  intro f i
  have w₁:=w.locked g
  have k₀:long5 (q₀:=1) k X W (fun e _=>(A e).1) (fun e _=>(A e).2)=couplet k X W A:=by
    funext e
    rfl
  have y:=o f i n p.raw j h p.cap (fun _=>v) w₀ w₁
  rw [k₀] at y
  exact y


/-- A genuinely cubic horizontal exception forced into a new vertical rank
has diffuse *physical* and rescaled *velocity* parameters jointly. The
degree, density price and cyclic order are arbitrary and fixed in advance. -/
theorem cubic_jump (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (k m:Nat):
    ∃N:Nat,0<N ∧ ∃ε L:K,0<ε ∧ 1≤L ∧
    ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {δ L':K}
      {V₀:V→K} {W₀:Quad V→K×K},N≤s.length→
      Raw s t X Y W R→Strong s t J→Height s t X Y W→
      L≤L'→Echo s t X W L' δ→8*δ*(R*R*R)<1→
      compatible t X (Cube X) V₀ W W₀→
      ∃U:V→K,Stock s U ∧ ScaledCube X U R ∧
        ∃c:K,0<c ∧ c*L'<1 ∧ ∃Z:V→K,∃A:Quad V→K×K,
          (∀i∈s,rad (Z i)≤1) ∧ Clear s t X Z ∧ Soft t X Z A (2*c) ∧
          compatible t X (fun p=>c*U p) Z W A ∧ Escapes s t X W A k m D ε:=by
  have z:1≤Array101.Reed.room R 1:=by unfold Array101.Reed.room;grind
  obtain ⟨N,i,ε,p,f⟩:=Slurry.orbit law cg bar cp z jp dp
    (show 1≤(2:K) by grind) k m 1
  have e:=Field.inv_mul_cancel (by grind:ε≠0)
  have y:0<ε⁻¹:=by
    apply Classical.byContradiction;intro h
    have:=OrderedRing.mul_nonneg (show 0≤ -ε⁻¹ by grind) (Std.le_of_lt p)
    grind
  refine ⟨N,i,ε,1+2*ε⁻¹,p,by grind,?_⟩
  intro s t X Y W δ L₁ V₀ W₀ n g j h l q w r
  obtain ⟨U,u,a,c,b,x,Z,A,v,k,d,o⟩:=cubic_escape cp g h (by grind:1≤L₁) r q w
  have y₀:=OrderedRing.mul_nonneg (Std.le_of_lt b) (show 0≤L₁-1 by grind)
  have v₀:=OrderedRing.mul_nonneg (Std.le_of_lt b) (show 0≤L₁-(1+2*ε⁻¹) by grind)
  have t₀:=OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0≤1-2*c*ε⁻¹ by grind)
  rw [show ε*(1-2*c*ε⁻¹)=ε-2*c by grind] at t₀
  exact ⟨_,u,a,c,b,x,Z,A,v,k,d,o,k.jump f g j h rp n b (by grind) (by grind) u v d o⟩

end Compression
end Ridge
end
end Aperture101.Motion

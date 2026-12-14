import ApertureSpray101
/- The full projected ambient projective space is a closed finite-coordinate linear space. -/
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

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (combine combine_apply upper sealedLinear steadied gain drop renew)
open Array101.Abel (box mem_box)

abbrev Plan (K:Type):=Motor K × List (Rail K)
def tint (M:Plan K) (x y:K) (l:List K) (o:Bool) : K:=
  if o then M.1.Y x y+Atrium.draw M.2 l true y
       else M.1.X x y+Atrium.draw M.2 l false x

section field
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem stir (L T:List (Rail K)) (a:K):
    ∃P:List (Rail K),∀l:List K,∀o:Bool,∀x:K,
      Atrium.draw P l o x = Atrium.draw L l o x + a*Atrium.draw T l o x:=by
  induction T generalizing L with
  | nil=>
    refine ⟨L,?_⟩
    intro l o x;rw [show Atrium.draw [] l o x=0 by cases l <;>rfl];grind
  | cons q T ih=>
    cases L with
    | nil=>
      obtain ⟨P,h⟩:=ih []
      refine ⟨(a*q.1,a*q.2.1,a*q.2.2)::P,?_⟩
      intro l o x
      cases l with
      | nil=>simp only [Atrium.draw];grind
      | cons z l=>
        have v:=h l o x
        simp only [Atrium.draw,plumb,rail] at v ⊢
        split <;> grind
    | cons p L=>
      obtain ⟨P,h⟩:=ih L
      refine ⟨(p.1+a*q.1,p.2.1+a*q.2.1,p.2.2+a*q.2.2)::P,?_⟩
      intro l o x
      cases l with
      | nil=>simp only [Atrium.draw];grind
      | cons z l=>
        have v:=h l o x
        simp only [Atrium.draw,plumb,rail]
        split <;> grind

theorem blend (M N:Plan K) (a:K):
    ∃P:Plan K,∀x y:K,∀l:List K,∀o:Bool,
      tint P x y l o=tint M x y l o+a*tint N x y l o:=by
  obtain ⟨L,h⟩:=stir M.2 N.2 a
  refine ⟨(combine M.1 N.1 a,L),?_⟩
  intro x y l o
  obtain ⟨u,v⟩:=combine_apply M.1 N.1 a x y
  simp only [tint,h,u,v]
  split <;> grind

def Ambient (s:List V) (x y U V₀:V→K) (Z:V→List K):Prop:=
  ∃M:Plan K,∀p∈s,painted M.1 M.2 (x p) (y p) (Z p) (U p) (V₀ p)

end field

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cut_exact (q:Raw s t X Y W R) (h:Pages t X Z₀ C₀)
    (c:compatible t X U₀ V₀ W W₀) (M:Plan K) (α:K):
    compatible t X (fun p=>α*trimX X Y U₀ Z₀ M.1 M.2 p)
      (fun p=>α*trimY X Y V₀ Z₀ M.1 M.2 p) W
      (fun e=>let u:=cache M.1 M.2 (W e) (C₀ e) (W₀ e);(α*u.1,α*u.2)):=by
  intro e v i
  have a:=cut_identity (U₀:=U₀) (V₀:=V₀) (W₀:=W₀) q h M.1 M.2 v i
  have b:=c e v i
  dsimp only at a ⊢
  grind only

def faint (s:List V) (x y U V₀:V→K) (Z:V→List K) (δ:K):Prop:=
  ∃M:Plan K,∀p∈s,Box δ (U p-tint M (x p) (y p) (Z p) false) ∧
    Box δ (V₀ p-tint M (x p) (y p) (Z p) true)

theorem closed_plan (cp:Supremum K) (h:¬Ambient s X Y U₀ V₀ Z₀):
    ∃a:K,0<a ∧ ¬faint s X Y U₀ V₀ Z₀ a:=by
  apply Classical.byContradiction
  intro no
  have g (n:Nat):faint s X Y U₀ V₀ Z₀ (tiny K n):=Classical.byContradiction
    (fun u=>no ⟨_,tiny_pos K n,u⟩)
  obtain ⟨f,p⟩:=Classical.axiomOfChoice g
  let F (M:Plan K) (j:V×Bool):=tint M (X j.1) (Y j.1) (Z₀ j.1) j.2
  let v (j:V×Bool):=if j.2 then V₀ j.1 else U₀ j.1
  have u (M N:Plan K) (a:K):∃U:Plan K,∀j,F U j=F M j+a*F N j:=by
    obtain ⟨T,h⟩:=blend M N a
    exact ⟨T,fun _=>h _ _ _ _⟩
  have z (i) (m:i∈box s [true,false]):Follows free (fun n=>F (f n) i) (v i):=by
    refine Motion.tiny_touch cp (Follows.fixed free (v i)) (free.all ?_)
    intro n
    have q:=p n _ (mem_box.mp m).1
    unfold F v
    unfold Box at *;split <;> grind
  obtain ⟨M,j,_⟩:=sealedLinear (r:=[]) u ⟨_,z,by simp⟩
  apply h
  exact ⟨M,fun i m=>⟨(j (i,false) (by simp [m])).symm,(j (i,true) (by simp [m])).symm⟩⟩

theorem twice_plan (cp:Supremum K) (h:¬Ambient s X Y U₀ V₀ Z₀):
    ∃a:K,0<a ∧ faint s X Y U₀ V₀ Z₀ (2*a) ∧ ¬faint s X Y U₀ V₀ Z₀ a:=by
  obtain ⟨a,b,p⟩:=closed_plan cp h
  let M:Plan K:=(⟨0,0,0,0,0,0,0,0⟩,[])
  obtain ⟨c,t⟩:=upper s (fun i=>U₀ i-tint M (X i) (Y i) (Z₀ i) false)
    (fun i=>V₀ i-tint M (X i) (Y i) (Z₀ i) true)
  have y₀ (z:K) (no:¬faint s X Y U₀ V₀ Z₀ z):z≤c:=by
    exact Std.not_lt.mp (fun v=>no ⟨M,fun i m=>⟨(t i m).1.widen (Std.le_of_lt v),
      (t i m).2.widen (Std.le_of_lt v)⟩⟩)
  obtain ⟨z,u,g⟩:=cp _ ⟨a,p⟩ ⟨c,y₀⟩
  have pp:=Std.lt_of_lt_of_le b (u a p)
  obtain ⟨k,q,e⟩:=scale_down (w:=(3:K)) (by grind) pp
  have w:∃d,¬faint s X Y U₀ V₀ Z₀ d ∧ k+k<d:=Classical.byContradiction fun no=>
    Std.not_lt.mpr (g _ (fun d n=>Std.not_lt.mp (fun y=>no ⟨_,n,y⟩))) (show k+k<z by grind)
  obtain ⟨d,h,j⟩:=w
  exact ⟨d,by grind,Classical.byContradiction (fun r=>Std.not_lt.mpr (u _ r)
    (show z<2*d by grind)),h⟩


def widenX (X Y U:V→K) (Z:V→List K) (M:Plan K) (α:K) (p:V):K:=
  α*trimX X Y U Z M.1 M.2 p
def widenY (X Y U:V→K) (Z:V→List K) (M:Plan K) (α:K) (p:V):K:=
  α*trimY X Y U Z M.1 M.2 p
def widenW (w S:Quad V→K×K) (C₀:Quad V→List (K×K)) (M:Plan K) (α:K) (e:Quad V):K×K:=
  let u:=cache M.1 M.2 (w e) (C₀ e) (S e)
  (α*u.1,α*u.2)

theorem lift_plan (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d:Nat) (rp:1≤R) (dp:0<d):
    ∃ε:K,0<ε ∧ ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
        {Z:V→List K} {C₀:Quad V→List (K×K)},
      N≤s.length→Raw s t X Y W R→Strong s t d→Height s t X Y W→
      Pages t X Z C₀→compatible t X U V₀ W W₀→¬Ambient s X Y U V₀ Z→
      ∃M:Plan K,∃α:K,α≠0 ∧
      let U' := widenX X Y U Z M α
      let V' := widenY X Y V₀ Z M α
      (∀p∈s,Box 1 (U' p) ∧ Box 1 (V' p)) ∧ Remote s X Y U' V' Z (4*d) ε:=by
  obtain ⟨N,np,A,al,w₀⟩:=Array101.Wave.force law cg bar cp R d (4*d) (by grind) dp (by omega)
  have g:0<gain R:=by unfold gain;grind
  have e:0<drop R:=by unfold drop;repeat' first|apply OrderedRing.mul_pos|grind
  obtain ⟨ε,ep,t⟩:=scale_down (OrderedRing.mul_pos g (OrderedRing.mul_pos
    (show 0<A by grind) (OrderedRing.mul_pos e (show (0:K)<2 by grind)))) (show (0:K)<1 by grind)
  refine ⟨ε,ep,N+1,by omega,?_⟩
  intro s T x y U V₀ w S Z C size q l h pg c no
  obtain ⟨a,p,⟨M,y₀⟩,m⟩:=twice_plan cp no
  obtain ⟨α,b,u⟩:=scale_down (show 0<2*a by grind) (show (0:K)<1 by grind)
  refine ⟨M,α,by grind,fun i mi=>⟨Array101.Reed.rescale b u (y₀ i mi).1,
    Array101.Reed.rescale b u (y₀ i mi).2⟩,?_⟩
  intro P L
  apply Nat.le_of_not_gt
  intro few
  have w₁:=cut_exact q pg (cut_exact q pg c M α) (P,L) 1
  have f:4*d*count s (fun i=>¬(Box ε (1*trimX x y (widenX x y U Z M α) Z P L i)∧
      Box ε (1*trimY x y (widenY x y V₀ Z M α) Z P L i)))<s.length:=by
    simpa only [low,Semiring.one_mul] using few
  have k:=steadied q h w₁ l (by omega) (w₀ (by omega) q l) al f
  have eq:(2*a)*(gain R*(A*(drop R*ε)))=a:=by
    rw [show (2*a)*(gain R*(A*(drop R*ε)))=a*(ε*(gain R*(A*(drop R*2)))) by grind,t]
    grind
  apply m
  obtain ⟨M₀,e₀⟩:=blend M (P,L) (2*a)
  refine ⟨M₀,fun i mi=>?_⟩
  rw [e₀,e₀]
  exact ⟨renew (by grind) u eq (k i mi).1,renew (by grind) u eq (k i mi).2⟩

end Ridge
end
end Aperture101.Motion

import ApertureFoyerTransfer101
/- A finite list of observations of a linear space is closed. Elimination uses a fresh pivot only if the observed functional is nonzero on the current kernel. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem axis (a:Space P) (z:P (fun _=>0)) (p:V):
    ∃g,P g ∧ ∀h,P h→h p=g p*h p:=by
  by_cases e:∃h,P h ∧ h p≠0
  · obtain ⟨h,q,b⟩:=e
    exact ⟨_,a.mul q (h p)⁻¹,fun f _=>by
      simp only [Field.inv_mul_cancel b,Semiring.one_mul]⟩
  exact ⟨_,z,fun h q=>by have n:=Classical.byContradiction (fun b=>e ⟨h,q,b⟩);grind⟩

theorem retain (a:Space P) (z:P (fun _=>0)) (u:∀n,P (rr n)) (h:Reads A s rr f):
    ∃g,P g ∧ ∀i∈s,g i=f i:=by
  induction s generalizing P rr f with
  | nil=>exact ⟨_,z,by simp⟩
  | cons p s ih=>
    obtain ⟨g,hg,y⟩:=axis a z p
    let T:=fun v=>P v ∧ v p=0
    have l:Space T:=by
      constructor
      · rintro v ⟨k,b⟩ c
        exact ⟨a.mul k c,by grind⟩
      rintro v w ⟨k,b⟩ ⟨m,j⟩ c
      exact ⟨a.erase k m c,by grind⟩
    let R:=fun n i=>rr n i-rr n p*g i
    let X:=fun i=>f i-f p*g i
    have k:∀n,T (R n):=by
      intro n
      refine ⟨a.erase (u n) hg (rr n p),?_⟩
      have e:=y _ (u n)
      unfold R
      grind
    have w (i:V) (m:i∈p::s):Follows A (fun n=>R n i) (X i):=
      (h _ m).sub ((h _ List.mem_cons_self).prod (Follows.fixed A _))
    obtain ⟨v,⟨v₁,v₂⟩,e⟩:=ih l ⟨z,rfl⟩ k (f:=X) (fun i m=>w _ (List.mem_cons_of_mem _ m))
    refine ⟨_,a.erase v₁ hg (-(f p)),?_⟩
    intro i m
    have b:v i=X i:=by
      rcases List.mem_cons.mp m with rfl|d
      · exact v₂.trans (same_limit (w i List.mem_cons_self) (Follows.fixed A 0)
          ((agree_iff ..).mpr (A.all (fun n=>(k n).2)))).symm
      exact e _ d
    unfold X at b
    grind


theorem fence (cp:Supremum K) (q:K→Prop) (h:∃δ,0<δ ∧ ¬q δ)
    (b:∃r,∀δ,¬q δ→δ≤r):
    ∃δ,0<δ ∧ ¬q δ ∧ q (2*δ):=by
  obtain ⟨v,i,j⟩:=h
  obtain ⟨r,p,u⟩:=cp (fun δ=>¬q δ) ⟨v,j⟩ b
  have l:=p v j
  apply Classical.byContradiction
  intro no
  obtain ⟨t,w,o⟩:=halve K
  have z:=u (r*t) (by
    intro d m
    by_cases g:0<d
    · have c:=p (2*d) (fun a=>no ⟨d,g,m,a⟩)
      have d₀:r*t+r*t=r:=by grind only
      grind
    have:=OrderedRing.mul_pos (show 0<r by grind) w
    grind)
  have d₀:r*t+r*t=r:=by grind only
  grind

def Close (s:List V) (P:(V→K)→Prop) (f:V→K) (d:K):Prop:=
  ∃g,P g ∧ ∀i∈s,Box d (f i-g i)

theorem cap_size (s:List V) (f:V→K):∃d:K,0≤d ∧ ∀i∈s,Box d (f i):=by
  induction s with
  | nil=>exact ⟨0,by grind,by simp⟩
  | cons i l ih=>
    obtain ⟨d,h,j⟩:=ih
    have w:=Burst.mag_nonneg (f i)
    refine ⟨d+rad (f i),by grind,?_⟩
    intro p m
    rcases List.mem_cons.mp m with rfl|o
    · rw [←Net.rad_box]
      grind
    exact (j p o).widen (by grind)

theorem solid (cp:Supremum K) (a:Space P) (z:P (fun _=>0))
    (e:¬∃g,P g ∧ ∀i∈s,g i=f i):
    ∃δ:K,0<δ ∧ ¬Close s P f δ ∧ Close s P f (2*δ):=by
  apply fence cp
  · apply Classical.byContradiction
    intro no
    have q (n:Nat):Close s P f (Meridian.tiny K n):=by
      apply Classical.byContradiction
      exact fun m=>no ⟨_,Meridian.tiny_pos K n,m⟩
    obtain ⟨rr,h⟩:=Classical.axiomOfChoice q
    apply e
    apply retain a z (A:=free) (fun n=>(h n).1)
    intro i m
    apply tiny_self cp
    intro n
    have v:Box (Meridian.tiny K n) (f i-rr n i):=(h n).2 i m
    change Box (Meridian.tiny K n) (rr n i-f i)
    unfold Box at *
    grind
  obtain ⟨d,_,h⟩:=cap_size s f
  refine ⟨d,?_⟩
  intro v y
  apply Classical.byContradiction
  intro k
  apply y
  refine ⟨_,z,?_⟩
  intro i m
  have:=h _ m
  unfold Box at *
  grind

end Foyer
end
end Aperture101.Motion

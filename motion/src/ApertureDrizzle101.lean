import ApertureShutter101
/- Simultaneously exclude all algebraic augmented motors over a countable field. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Fog.rails {U:List (Rail K)→(Nat→Quad V)→Prop} (g:Library S) (n:Nat)
    (h:∀L,Fog free A.t A.pay (U L)):
    Fog free A.t A.pay (fun e=>∃L:List (Rail K),Marked S L ∧ L.length=n ∧ U L e):=by
  induction n generalizing U with
  | zero=>
    apply (h []).mono
    rintro e _ ⟨L,_,z,v⟩
    rwa [List.eq_nil_of_length_eq_zero z] at v
  | succ n ih=>
    have w:=Fog.labeled g (fun x=>Fog.labeled g (fun y=>Fog.labeled g
      (fun z=>ih (U:=fun l=>U ((x,y,z)::l)) (fun _=>h _))))
    apply w.mono
    rintro e _ ⟨_|⟨⟨x,y,z⟩,l⟩,m,a,b⟩
    · simp at a
    have u:=m _ (.head _)
    exact ⟨_,u.1,_,u.2.1,_,u.2.2,l,fun p j=>m _ (List.mem_cons.mpr (.inr j)),
      Nat.succ.inj a,b⟩

namespace Plate
theorem single (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (M:Motor K) (L:List (Rail K)):
    Fog free A.t A.pay (fun e=>Tagged M L (P.ext (atSlot .A e)) (A.hit .A e)):=by
  intro q p
  obtain ⟨N,_,δ,dp,hb⟩:=gauged r.law r.cg r.bar r.cp R J q H ε rp jp p ep M L
  obtain ⟨M',b'⟩:=tiny_after r.cp dp
  let X:=fun n=>trimX (A.x n) (A.y n) (A.u n) (fun p=>tones (P.ξ n p)) M L
  let Y:=fun n=>trimY (A.x n) (A.y n) (A.v n) (fun p=>tones (P.ξ n p)) M L
  refine ⟨fun n e=>low (X n) (Y n) δ (name .A e),free.tails ⟨N+M',?_⟩,?_⟩
  · intro n a
    have g:=hb (Nat.le_trans (show N≤n by omega) (Nat.le_of_lt (h.cloud.big n)))
      (h.cloud.raw n) (h.cloud.strong n) (h.cloud.height n)
      (C:=fun e=>outlines (P.σ n e) (P.τ n e)) (Z:=fun p=>tones (P.ξ n p))
      (fun e me i=>(h.ready n).line me i) (h.ready n).quiet
      ((h.cloud.rate n).widen (Std.le_of_lt (b' n (by omega)))) (h.cloud.small n) (h.remote n)
    unfold Album.pay
    rw [Nat.pow_two]
    refine Nat.le_trans (Nat.mul_le_mul_left q (star_bill (h.cloud.raw n).gr (low (X n) (Y n) δ))) ?_
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt g)
  intro e j a
  obtain ⟨x,y,u,v⟩:=h.cloud.label r.cp (h.cloud.visits j .A)
  have w:=h.stage r.cp (h.cloud.visits j .A)
  have l:=follows_add ((Follows.fixed free M.i).prod x) ((Follows.fixed free M.j).prod y)
  have b:=u.sub (follows_add (follows_add (follows_add (follows_add (Follows.fixed free M.p)
    ((Follows.fixed free M.a).prod x)) ((Follows.fixed free M.b).prod y)) (l.prod x))
    (w.rails x L false))
  have c:=v.sub (follows_add (follows_add (follows_add (follows_add (Follows.fixed free M.q)
    ((Follows.fixed free M.c).prod x)) ((Follows.fixed free M.d).prod y)) (l.prod y))
    (w.rails y L true))
  let i:=atSlot .A e
  let z:=A.pt i
  have e₁:z.u-(M.X z.x z.y+Atrium.draw L (P.ext i) false z.x)=0:=by
    have eq:z.u=M.X z.x z.y+Atrium.draw L (P.ext i) false z.x:=a.1
    grind only
  have e₂:z.v-(M.Y z.x z.y+Atrium.draw L (P.ext i) true z.y)=0:=by
    have eq:z.v=M.Y z.x z.y+Atrium.draw L (P.ext i) true z.y:=a.2
    grind only
  change Follows free (fun n=>X n (i n)) (z.u-(M.X z.x z.y+Atrium.draw L (P.ext i) false z.x)) at b
  change Follows free (fun n=>Y n (i n)) (z.v-(M.Y z.x z.y+Atrium.draw L (P.ext i) true z.y)) at c
  rw [e₁] at b
  rw [e₂] at c
  apply free.more (free.both (b δ dp) (c δ dp))
  intro m a
  simp only [show ∀z:K,z-0=z by intros;grind] at a
  exact a

theorem all_motors (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (g:Library S):
    Fog free A.t A.pay (fun e=>∃M:Motor K,(∀x∈M.script8,S x) ∧
      ∃L:List (Rail K),Marked S L ∧ L.length=q₀ ∧ Tagged M L (P.ext (atSlot .A e)) (A.hit .A e)):=
  Fog.motors g (fun M=>Fog.rails g q₀ (h.single r rp jp ep M))

end Plate
end Ridge
end
end Aperture101.Motion

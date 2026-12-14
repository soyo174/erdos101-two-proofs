import ApertureDiffusion101
/- Triangular soft columns and their standard parts. The old basis is not assumed to span any exact scalar space. -/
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

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

def rest {q:Nat} (Z:ι→Fin (q+1+1+1)→K):ι→Fin (q+1+1)→K:=fun p i=>Z p i.succ

def first {q:Nat} (Z:ι→Fin (q+1+1+1)→K):ι→K:=fun p=>Z p (Fin.succ (Fin.succ 0))

def Rungs (s:List V) (X Y:V→K) (H:Nat) (ε:K):
    (q:Nat)→(V→Fin (q+1+1)→K)→Prop
  | 0,_=>True
  | q+1,Z=>Rungs s X Y H ε q (rest Z) ∧
    Remote s X Y (fun _=>0) (first Z) (fun p=>tones (rest Z p)) H ε

structure Framelet (s:List V) (t:List (Quad V)) (X Y:V→K)
    (Z:V→Fin (q₀+1+1)→K) (σ τ:Quad V→Fin (q₀+1+1)→K)
    (H:Nat) (R ε δ:K):Prop where
  scale:∀i,∀p∈s,rad (Z p i)≤1
  cells:Family t X (List.finRange (q₀+1+1)) Z σ τ R δ
  steps:Rungs s X Y H ε q₀ Z

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Framelet.quiet (g:Framelet s t X Y Y₁ σ₁ τ₁ H R ε δ) (p:V) (v:p∈s):
    ∀u∈tones (Y₁ p),rad u≤1:=by
  intro u hu
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
  exact g.scale i.succ _ v

theorem Framelet.widen (g:Framelet s t X Y Y₁ σ₁ τ₁ H R ε δ) (u:δ≤η):
    Framelet s t X Y Y₁ σ₁ τ₁ H R ε η:=⟨g.scale,g.cells.widen u,g.steps⟩

theorem Framelet.lines (g:Framelet s t X Y Y₁ σ₁ τ₁ H R ε δ) (rp:1≤R):
    Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ (rack R) δ:=by
  have d:R≤rack R:=by unfold rack;have:=OrderedRing.mul_nonneg (show 0≤R by grind) (show 0≤R by grind);grind
  refine ⟨g.cells.lines,?_⟩
  intro i m e f
  obtain ⟨u,v⟩:=g.cells.sizes i m e f
  exact ⟨u.widen d,v.widen d⟩

def Preview (V:Type) (R:K) (J H:Nat) (ε:K) (q:Nat):Prop:=
  ∀{D m:Nat} {F:ChartCoef K},0<D→(∃i∈ilist m (5+2*q),F i≠0)→
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
        {Y:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Height s t x y W→bounded t W R→
      Framelet s t x y Y σ τ H R ε δ→
      D*count t (fun e=>Box δ (script m F (long5 0 x W σ τ e)))<s.length^2

structure Batch (A:Album V K) (P:Prism V K q₀) (R:K) (J H:Nat) (ε:K):Prop where
  cloud:Mist A R J H ε
  ready:∀n,Framelet (A.s n) (A.t n) (A.x n) (A.y n) (P.ξ n) (P.σ n) (P.τ n) H R ε (tiny K n)
  remote:∀n,Remote (A.s n) (A.x n) (A.y n) (A.u n) (A.v n)
    (fun p=>tones (P.ξ n p)) H ε
  previous:Preview V R J H ε q₀

namespace Batch
theorem stage (h:Batch A P R J H ε) (cp:Supremum K) (m:Seen free A.s p):
    Aligned (fun n=>tones (P.ξ n (p n))) (P.ext p):=by
  unfold Prism.ext tones
  generalize extra q₀=L
  induction L with
  | nil=>exact .nil
  | cons i L ih=>
    refine .cons (reads cp (R:=1) ?_) ih
    exact free.more m (fun n t=>(rad_box ..).mp
      ((h.ready n).scale i.succ _ t))

theorem path (h:Batch A P R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>(Atrium.keys (outlines (P.σ n (e n)) (P.τ n (e n)))).reverse)
      (Atrium.keys (P.rows e)).reverse:=by
  apply Aligned.rev
  simp only [Prism.rows,Atrium.keys,outlines,List.flatMap_map]
  generalize extra q₀=L
  induction L with
  | nil=>exact .nil
  | cons i L ih=>
    refine .cons (reads cp (R:=R) ?_) (.cons (reads cp (R:=R) ?_) ih)
    · exact free.more m (fun n a=>((h.ready n).cells.sizes i.succ (List.mem_finRange _) _ a).1)
    exact free.more m (fun n a=>((h.ready n).cells.sizes i.succ (List.mem_finRange _) _ a).2)

theorem tones_eq (h:Batch A P R J H ε) (cp:Supremum K) (m:Seen free A.t e) (o:Role):
    P.ext (atSlot o e)=aug (P.rows e) (A.hit o e).x:=by
  simp only [Prism.ext,Prism.rows,tones,aug,outlines,List.map_map]
  apply List.map_congr_left
  intro i _
  have x:=(h.cloud.label cp (h.cloud.visits m o)).1
  have z:=(reads cp (R:=1) (X:=fun n=>P.ξ n (atSlot o e n) i.succ)
    (free.more (h.cloud.visits m o) (fun n t=>(rad_box ..).mp
      ((h.ready n).scale i.succ _ t))))
  have a:=reads cp (R:=R) (X:=fun n=>P.σ n (e n) i.succ)
    (free.more m (fun n v=>((h.ready n).cells.sizes i.succ (List.mem_finRange _) _ v).1))
  have b:=reads cp (R:=R) (X:=fun n=>P.τ n (e n) i.succ)
    (free.more m (fun n v=>((h.ready n).cells.sizes i.succ (List.mem_finRange _) _ v).2))
  have d:Follows free (fun n=>P.ξ n (atSlot o e n) i.succ-
      (P.σ n (e n) i.succ*A.x n (atSlot o e n)+P.τ n (e n) i.succ)) 0:=by
    intro δ dp
    obtain ⟨N,t⟩:=tiny_after cp dp
    exact free.more (free.both m (free.tails (show ∃M:Nat,∀j:Nat,M≤j→N≤j from ⟨N,fun _ t=>t⟩))) (fun n p=>by
      have j:=((h.ready n).cells.lines i.succ (List.mem_finRange _) _ p.1 o).widen (Std.le_of_lt (t _ p.2))
      rw [show ∀v:K,v-0=v from by intro;grind]
      exact j)
  have d':=same_limit (z.sub (follows_add (a.prod x) b)) d rfl
  have eq (u v:K) (a:u-v=0):u=v:=by grind
  exact eq _ _ d'

theorem loose (h:Batch A P R J H ε) (r:Tests V K) (_rp:1≤R) (_jp:0<J) (g:Library S):
    Fog free A.t A.pay (fun e=>¬Untied S (P.coat A e)):=by
  apply Fog.loose g (k:=5+2*q₀) (fun e=>P.coat_len e)
  intro n F u q p
  obtain ⟨N,_,δ,dp,hb⟩:=h.previous p u
  obtain ⟨L,b⟩:=tiny_after r.cp dp
  refine ⟨fun m e=>Box δ (script n F (long5 0 (A.x m) (A.w m) (P.σ m) (P.τ m) e)),
    free.tails ⟨N+L,?_⟩,?_⟩
  · intro m v
    exact Nat.le_of_lt (hb (Nat.le_trans (show N≤m by omega) (Nat.le_of_lt (h.cloud.big m)))
      (h.cloud.raw m) (h.cloud.strong m) (h.cloud.height m) (h.cloud.pos m)
      ((h.ready m).widen (Std.le_of_lt (b m (by omega)))))
  intro e j b
  have c:=((h.cloud.ray5 r.cp j).append (h.path r.cp j)).scripted (G:=fun _=>F) (F:=F) (n:=n)
    (fun _ _=>Follows.fixed free _)
  unfold Prism.coat at b
  rw [b] at c
  apply free.more (c δ dp)
  intro m a
  simpa only [show ∀z:K,z-0=z by intros;grind] using! a



theorem single (h:Batch A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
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
      (((h.ready n).cells.widen (Std.le_of_lt (b' n (by omega)))).blurred
        (by grind : 0≤R) (Std.le_of_lt dp)) (h.ready n).quiet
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

theorem all_motors (h:Batch A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J)
    (ep:0<ε) (g:Library S):
    Fog free A.t A.pay (fun e=>∃M:Motor K,(∀x∈M.script8,S x) ∧
      ∃L:List (Rail K),Marked S L ∧ L.length=q₀ ∧ Tagged M L (P.ext (atSlot .A e)) (A.hit .A e)):=
  Fog.motors g (fun M=>Fog.rails g q₀ (h.single r rp jp ep M))


end Batch
end Slurry
end Ridge
end
end Aperture101.Motion

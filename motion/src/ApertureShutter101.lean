import ApertureSketchpad101
/- Standard-part propagation for every active axis of one fixed-length frame. -/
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

structure Prism (V K:Type) (q:Nat) where
  ξ:Nat→V→Fin (q+1+1)→K
  σ:Nat→Quad V→Fin (q+1+1)→K
  τ:Nat→Quad V→Fin (q+1+1)→K

structure Plate (A:Album V K) (P:Prism V K q₀) (R:K) (J H:Nat) (ε:K):Prop where
  cloud:Mist A R J H ε
  ready:∀n,Facet (A.s n) (A.t n) (A.x n) (A.w n) (P.ξ n) (P.σ n) (P.τ n) J R
  remote:∀n,Remote (A.s n) (A.x n) (A.y n) (A.u n) (A.v n)
    (fun p=>tones (P.ξ n p)) H ε

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Aligned.append {r:List K} {f g:Nat→List K} (h:Aligned f l) (k:Aligned g r):
    Aligned (fun n=>f n++g n) (l++r):=by
  induction h with
  | nil=>exact k
  | cons p _ ih=>exact .cons p ih

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Aligned.rev {f:Nat→List K} (h:Aligned f l):
    Aligned (fun n=>(f n).reverse) l.reverse:=by
  induction h with
  | nil=>exact .nil
  | cons p _ ih=>
    simp only [List.reverse_cons]
    exact ih.append (.cons p .nil)

theorem Aligned.rails {f:Nat→K} {v:Nat→List K} {x:K}
    (h:Aligned v l) (a:Follows free f x) (A:List (Rail K)) (o:Bool):
    Follows free (fun n=>Atrium.draw A (v n) o (f n)) (Atrium.draw A l o x):=by
  induction h generalizing A with
  | nil=>
    cases A <;>simp only [Atrium.draw] <;> exact Follows.fixed free _
  | cons p _ ih=>
    cases A with
    | nil=>exact Follows.fixed free 0
    | cons t A=>
      have q:=follows_add (Follows.fixed free (rail t o)) ((Follows.fixed free t.2.2).prod a)
      exact follows_add (q.prod p) (ih A)

namespace Prism
variable (P:Prism V K q₀)

def ext (p:Nat→V):List K:=
  tones (fun i=>read fun n=>P.ξ n (p n) i)
def rows (e:Nat→Quad V):List (K×K):=
  outlines (fun i=>read fun n=>P.σ n (e n) i)
    (fun i=>read fun n=>P.τ n (e n) i)
def coat (A:Album V K) (e:Nat→Quad V):List K:=A.base5 e++(Atrium.keys (P.rows e)).reverse
def face4 (A:Album V K) (e:Nat→Quad V):List K:=A.base4 e++(Atrium.keys (P.rows e)).reverse
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rows_len (e:Nat→Quad V):(P.rows e).length=q₀:=outlines_len _ _
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ext_len (p:Nat→V):(P.ext p).length=q₀:=tones_len _
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coat_len (e:Nat→Quad V):(P.coat A e).length=5+2*q₀:=by
  simp [coat,Album.base5,keys_len,rows_len];omega

theorem ext_eq (a:free.p (fun n=>p n=q n)):P.ext p=P.ext q:=by
  unfold ext
  congr 1
  funext i
  exact read_irrel (free.more a (fun n e=>by rw [e]))
end Prism

variable {P:Prism V K q₀}
namespace Plate
theorem stage (h:Plate A P R J H ε) (cp:Supremum K) (m:Seen free A.s p):
    Aligned (fun n=>tones (P.ξ n (p n))) (P.ext p):=by
  unfold Prism.ext tones
  generalize extra q₀=L
  induction L with
  | nil=>exact .nil
  | cons i L ih=>
    refine .cons (reads cp (R:=1) ?_) ih
    exact free.more m (fun n t=>(rad_box ..).mp
      ((h.ready n).frame.scale i.succ (Fin.succ_ne_zero _) _ t))

theorem path (h:Plate A P R J H ε) (cp:Supremum K) (m:Seen free A.t e):
    Aligned (fun n=>(Atrium.keys (outlines (P.σ n (e n)) (P.τ n (e n)))).reverse)
      (Atrium.keys (P.rows e)).reverse:=by
  apply Aligned.rev
  simp only [Prism.rows,Atrium.keys,outlines,List.flatMap_map]
  generalize extra q₀=L
  induction L with
  | nil=>exact .nil
  | cons i L ih=>
    refine .cons (reads cp (R:=rack R) ?_) (.cons (reads cp (R:=rack R) ?_) ih)
    · exact free.more m (fun n a=>((h.ready n).lines.sizes i.succ (List.mem_finRange _) _ a).1)
    exact free.more m (fun n a=>((h.ready n).lines.sizes i.succ (List.mem_finRange _) _ a).2)

theorem tones_eq (h:Plate A P R J H ε) (cp:Supremum K) (m:Seen free A.t e) (o:Role):
    P.ext (atSlot o e)=aug (P.rows e) (A.hit o e).x:=by
  simp only [Prism.ext,Prism.rows,tones,aug,outlines,List.map_map]
  apply List.map_congr_left
  intro i _
  have x:=(h.cloud.label cp (h.cloud.visits m o)).1
  have z:=(reads cp (R:=1) (X:=fun n=>P.ξ n (atSlot o e n) i.succ)
    (free.more (h.cloud.visits m o) (fun n t=>(rad_box ..).mp
      ((h.ready n).frame.scale i.succ (Fin.succ_ne_zero _) _ t))))
  have a:=reads cp (R:=rack R) (X:=fun n=>P.σ n (e n) i.succ)
    (free.more m (fun n v=>((h.ready n).lines.sizes i.succ (List.mem_finRange _) _ v).1))
  have b:=reads cp (R:=rack R) (X:=fun n=>P.τ n (e n) i.succ)
    (free.more m (fun n v=>((h.ready n).lines.sizes i.succ (List.mem_finRange _) _ v).2))
  exact same_limit z (follows_add (a.prod x) b)
    ((agree_iff ..).mpr (free.more m (fun n v=>(h.ready n).lines.lines i.succ (List.mem_finRange _) _ v o)))

theorem loose (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R) (jp:0<J) (g:Library S):
    Fog free A.t A.pay (fun e=>¬Untied S (P.coat A e)):=by
  apply Fog.loose g (k:=5+2*q₀) (fun e=>P.coat_len e)
  intro n F u q p
  obtain ⟨N,_,δ,dp,hb⟩:=panorama r.law r.cg r.bar r.cp (by grind : 0≤R) jp p 0 u
  refine ⟨fun m e=>Box δ (script n F (long5 0 (A.x m) (A.w m) (P.σ m) (P.τ m) e)),
    free.tails ⟨N,?_⟩,?_⟩
  · intro m v
    exact Nat.le_of_lt (hb (Nat.le_trans v (Nat.le_of_lt (h.cloud.big m)))
      (h.cloud.raw m) (h.cloud.strong m) (h.ready m))
  intro e j b
  have c:=((h.cloud.ray5 r.cp j).append (h.path r.cp j)).scripted (G:=fun _=>F) (F:=F) (n:=n)
    (fun _ _=>Follows.fixed free _)
  unfold Prism.coat at b
  rw [b] at c
  apply free.more (c δ dp)
  intro m a
  simpa only [show ∀z:K,z-0=z by intros;grind] using! a

end Plate
end Ridge
end
end Aperture101.Motion

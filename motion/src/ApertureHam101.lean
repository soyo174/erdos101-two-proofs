import ApertureMajor101
/- Finite ham sandwich via the antipodal boundary identity; exact weak signs are obtained by compactness. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


namespace Borsuk
open Array101.Hol (count)
open Array101.Harp (dot)
variable {N:Nat}

variable {f g:List V→Bool} {a:V} {L:List V} {R:V→V} {μ:List V→V}
  {j n:Nat} {h:V→Prop} {color:V→Nat} {sgn:V→Bool} {b₀:Bool}
open Array101.Harp (unit Linear dot_linear)
variable {a₀ b₁:Vec K N} {q:Vec K N→K} {L₁ L₂:List (Vec K N)} {p:Fin (N+1)}
  {d₀ r₀ δ ε:K}
variable {a b:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Hol (count_mono)
variable {s:List (List V)} {u:V→Vec K N} {t:List V}

open Meridian (tiny tiny_pos tiny_follows)
variable {A:Ultra} {X Y:Nat→Vec K N}

theorem tot_limit {x:Nat→I→K} {y:I→K} (l:List I)
    (h:∀i,Follows A (fun n=>x n i) (y i)):
    Follows A (fun n=>Variation.tot l (x n)) (Variation.tot l y):=by
  induction l with
  | nil=>exact Follows.fixed _ 0
  | cons i l ih=>
    simp only [Variation.tot,List.map_cons,List.sum_cons]
    exact Glint.sum_limit (h i) ih

theorem dot_limit (a:∀i,Follows A (fun n=>X n i) (a₀ i))
    (b:∀i,Follows A (fun n=>Y n i) (b₁ i)):
    Follows A (fun n=>dot (X n) (Y n)) (dot a₀ b₁):=by
  exact tot_limit (x:=fun n i=>X n i*Y n i) _ (fun i=>(a i).prod (b i))

theorem compact (cp:Supremum K) (X:Nat→Vec K N) (h:∀n,∀i,Box 1 (X n i)):
    ∃c:Vec K N,∀i,Follows free (fun n=>X n i) (c i):=
  Classical.axiomOfChoice (fun i=>bounded cp (free.all (fun n=>h n i)))

theorem positive_test (cp:Supremum K) {z:Nat→K} (g:Follows free z x) (p:0<x):
    free.p (fun n=>tiny K n<z n):=by
  let d:=x*(3:K)⁻¹
  have h:3*d=x:=by
    have m:=Field.mul_inv_cancel (show (3:K)≠0 by grind)
    unfold d;grind only
  have u:0<d:=by grind
  apply free.more (free.both (g d u) (tiny_follows cp d u))
  intro n r
  unfold Box at r;grind only

theorem pass (cp:Supremum K) (g:∀i,Follows free (fun n=>X n i) (a₀ i))
    (h:∀n,¬Vote (tiny K n) u (X n) t):2*count t (fun i=>0<dot a₀ (u i))≤t.length:=by
  have e:free.p (fun n=>∀i∈t,0<dot a₀ (u i)→tiny K n<dot (X n) (u i)):=by
    apply free.every
    intro i _
    by_cases p:0<dot a₀ (u i)
    · have q:=dot_limit (X:=X) (Y:=fun _=>u i) (b₁:=u i) g (fun _=>Follows.fixed _ _)
      exact free.more (positive_test cp q p) (fun _ q _=>q)
    exact free.all (fun _ hx=>(p hx).elim)
  obtain ⟨n,l⟩:=Ultra.exists_at e
  exact Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _ l)) (Nat.le_of_not_gt (h n))

theorem bisect (cp:Supremum K) (s:List (List V)) (hs:s.length≤N) (u:V→Vec K N):
    ∃c:Vec K N,Fair u s c:=by
  obtain ⟨X,p⟩:=Classical.axiomOfChoice (fun n=>soft cp s hs u (tiny_pos K n))
  obtain ⟨Y,q⟩:=Classical.axiomOfChoice (fun n=>(p n).1.2)
  obtain ⟨x,h⟩:=compact cp X (fun n=>(p n).1.1)
  obtain ⟨y,g⟩:=compact cp Y (fun n=>(q n).1)
  have b:dot y x=1:=same_limit (dot_limit (X:=Y) (Y:=X) g h) (Follows.fixed _ 1)
    ((agree_iff _ _ _).mpr (free.all (fun n=>(q n).2)))
  refine ⟨x,?_,?_⟩
  · apply Classical.byContradiction; intro no
    have w:anti x=x:=by
      funext i
      have a:x i=0:=Classical.byContradiction (fun v=>no ⟨i,v⟩)
      unfold anti;grind
    have e:=lin_anti (dot_linear y) x
    rw [w,b] at e
    grind
  intro t m
  refine ⟨pass cp (X:=X) h (fun n=>((p n).2 t m).1),?_⟩
  have j:∀i,Follows free (fun n=>anti (X n) i) (anti x i):=by
    intro i
    have q:=(Follows.fixed free (0:K)).sub (h i)
    simpa only [anti,show ∀a:K,0-a= -a by intro a;grind] using q
  have w:=pass cp (X:=fun n=>anti (X n)) j (t:=t) (u:=u) (fun n=>((p n).2 t m).2)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _ ?_)) w
  intro i _ a
  rw [commute_dot,lin_anti (dot_linear _),commute_dot]
  grind

theorem ham (cp:Supremum K):Ham V K:=fun s h u=>bisect cp s h u

end Borsuk

end
end Aperture101.Motion

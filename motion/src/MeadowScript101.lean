import MeadowRim101
namespace Array101.Meadow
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


theorem ilist_bridge (n d:Nat):
    ilist n (d+1)=(Abel.box (List.range n) (ilist n d)).map (fun v=>v.1::v.2):=by
  simp only [ilist,Abel.box,List.map_flatMap,List.map_map,Function.comp_def]

theorem ilist_length (n d:Nat):(ilist n d).length=n^d:=by
  induction d with
  | zero=>simp [ilist]
  | succ d ih=>
    rw [ilist_bridge,List.length_map,Abel.box_length,List.length_range,ih,Nat.pow_succ,Nat.mul_comm]

theorem ilist_clean (n d:Nat):(ilist n d).Nodup:=by
  induction d with
  | zero=>simp [ilist]
  | succ d ih=>
    rw [ilist_bridge]
    apply Abel.cleanMap (Abel.cleanBox List.nodup_range ih)
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2

theorem rows_of (p:k≤n^d):
    ∃a:Fin k→ExpKey,(∀i,a i∈ilist n d) ∧ ∀i j,a i=a j→i=j:=by
  rw [←ilist_length] at p
  let read:=fun i:Fin k=>(ilist n d).get ⟨i.val,Nat.lt_of_lt_of_le i.isLt p⟩
  refine ⟨read,fun i=>List.get_mem _ _,?_⟩
  intro i j eq
  have u:=Nat.lt_of_lt_of_le i.isLt p
  have v:=Nat.lt_of_lt_of_le j.isLt p
  apply Fin.ext
  apply (List.getElem?_inj (j:=j.val) u (ilist_clean n d)).mp
  rw [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v]
  exact congrArg some eq

theorem linear_stripe (q:Fin n→K) (a:Fin n→Nat→K) (m:Nat) (z:K):
    stripe m (fun j=>Harp.dot q (fun i=>a i j)) z=
      Harp.dot q (fun i=>stripe m (a i) z):=by
  induction m generalizing a with
  | zero=>simp only [stripe];exact (Harp.dot_linear q).zero.symm
  | succ m ih=>
    simp only [stripe]
    rw [ih (fun i j=>a i (j+1))]
    have h:=Harp.dot_linear q (fun i=>a i 0) (fun i=>stripe m (fun j=>a i (j+1)) z) z
    simpa only [CommSemiring.mul_comm] using h.symm

theorem linear_script (q:Fin n→K) (a:Fin n→ChartCoef K) (m:Nat) (l:List K):
    script m (fun j=>Harp.dot q (fun i=>a i j)) l=Harp.dot q (fun i=>script m (a i) l):=by
  induction l generalizing a with
  | nil=>rfl
  | cons z l ih=>
    simp only [script]
    rw [show (fun j=>script m (fun k=>Harp.dot q (fun i=>a i (j::k))) l)=
      (fun j=>Harp.dot q (fun i=>script m (fun k=>a i (j::k)) l)) by
        funext j;exact ih (fun i k=>a i (j::k))]
    exact linear_stripe q (fun i j=>script m (fun k=>a i (j::k)) l) m z

theorem play {q:Fin n→K} (a:Fin n→ExpKey)
    (h:∀i j,a i=a j→i=j) (j:Fin n):
    Harp.dot q (fun i=>if a i=a j then 1 else 0)=q j:=by
  have eq:=Variation.diagonal (List.nodup_finRange n) q j
  rw [if_pos (List.mem_finRange j)] at eq
  refine Eq.trans ?_ eq
  apply Variation.same
  intro i _
  by_cases e:i=j
  · subst i;simp [Semiring.mul_one]
  simp only [if_neg e,if_neg (show a i≠a j from fun w=>e (h _ _ w)),Semiring.mul_zero]

theorem Crop.write (l:List (E→K)) (h:l⊆xs) (m:Nat) (c:ChartCoef K):
    Crop xs (l.length*m) (fun i=>script m c (read l i)):=by
  induction l generalizing c with
  | nil=>simp only [read,List.map_nil,script];exact .const _
  | cons x l ih=>
    rw [List.length_cons,Nat.succ_mul]
    exact .strand (C:=fun j i=>script m (fun t=>c (j::t)) (read l i)) m
      (fun j _=>ih (fun _ k=>h (by simp [k])) _) (h (by simp))


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bisect (ham:Borsuk.Ham V K) (s:List (List V)) (l:List (V→K))
    (n:Nat) (p:s.length<n^l.length):
    ∃f:ChartCoef K,(∃j∈ilist n l.length,f j≠0) ∧
       ∀t∈s,2*count t (fun i=>0<script n f (read l i))≤t.length ∧
         2*count t (fun i=>script n f (read l i)<0)≤t.length:=by
  obtain ⟨a,e,g⟩:=rows_of (k:=s.length+1) p
  let B:=fun i j=>if a i=j then (1:K) else 0
  obtain ⟨c,⟨i,u⟩,k⟩:=ham s (Nat.le_refl _) (fun v j=>script n (B j) (read l v))
  refine ⟨(fun j=>Harp.dot c (fun i=>B i j)),⟨_,e i,?_⟩,?_⟩
  · exact fun z=>u ((play (q:=c) a g i).symm.trans z)
  simp only [linear_script];exact k

end
end Array101.Meadow
#print axioms Array101.Meadow.bisect
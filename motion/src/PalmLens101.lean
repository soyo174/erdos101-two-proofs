import PalmAnchor101
import PalmRipe101
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Aperture101.Germ Aperture101.Meridian
open CapVal101 CapViewAD101 Array101.Hol
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V E K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s : List V} {t : List E} {r:Row V E} {x y : V → K} {z : E → K×K}
  {X Y : Nat→V→K} {W : Nat→E→K×K} {R : K} {N D I J : Nat} {i j : Role}


def Normal (A:Ultra) (t:List E) (W:Nat→E→K×K) (z:E→K×K) (p:E) (k:Nat→K):=
  ∀e∈t,Follows A (fun n=>((W n e).1-(W n p).1)*k n) (z e).1 ∧
          Follows A (fun n=>((W n e).2-(W n p).2)*k n) (z e).2
structure Scene (A:Ultra) (r:Row V E) (t:List E) (x y:V→K) (X Y:Nat→V→K)
    (W:Nat→E→K×K) (z:E→K×K) (p:E) (k:Nat→K) : Prop where
  sample : Sample A r t x X Y W
  geometry : Geometry r t x y z
  normal : Normal A t W z p k

private def mag (u:K):=if 0≤u then u else -u
private theorem narrow {u v:K} (h:mag u ≤ mag v) (ne:v≠0) : Box 1 (u*v⁻¹):=by
  have a:=Field.mul_inv_cancel ne
  by_cases q:0≤v⁻¹
  · have e:0≤v:=by
      by_cases l:0≤v
      · exact l
      have:=OrderedRing.mul_nonneg (show 0≤-v by grind) q
      grind
    have f:=OrderedRing.mul_le_mul_of_nonneg_right (show u≤v by unfold mag at h;split at h<;>grind) q
    have g:=OrderedRing.mul_le_mul_of_nonneg_right (show -u≤v by unfold mag at h;split at h<;>grind) q
    unfold Box;grind
  have m:0≤-v⁻¹:=by grind
  have e:v≤0:=by
    by_cases l:v≤0
    · exact l
    have:=OrderedRing.mul_nonneg (show 0≤v by grind) m
    grind
  have f:=OrderedRing.mul_le_mul_of_nonneg_right (show u≤-v by unfold mag at h;split at h<;>grind) m
  have g:=OrderedRing.mul_le_mul_of_nonneg_right (show -u≤-v by unfold mag at h;split at h<;>grind) m
  unfold Box;grind

theorem Sample.normalized (cp:Supremum K) (g:Sample A r t x X Y W) (l:1<t.length) :
    ∃z p k,Normal A t W z p k ∧ ∃e∈t,∃u∈t,z e≠z u:=by
  obtain ⟨p,hp⟩:=List.exists_mem_of_length_pos (by omega:0<t.length)
  have q:∃e∈t,e≠p:=by
    apply Classical.byContradiction
    intro no
    have hs:t⊆[p]:=fun i m=>List.mem_singleton.mpr
      (Classical.byContradiction fun n=>no ⟨i,m,n⟩)
    have:=g.nd.length_le_of_subset hs
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨e,he,ne⟩:=q
  let f:=fun (n:Nat) (i:E×Bool)=> if i.2 then (W n i.1).1-(W n p).1 else (W n i.1).2-(W n p).2
  let L:=t.flatMap (fun i=>[(i,true),(i,false)])
  have mem (u:E) (hu:u∈t) (b:Bool) : (u,b)∈L:=by
    apply List.mem_flatMap.mpr
    exact ⟨u,hu,by cases b<;>simp⟩
  obtain ⟨j,hj,maxi⟩:=A.some L (fun n i=>∀v∈L,-mag (f n i) ≤ -mag (f n v))
    (A.all (fun n=>Net.least (fun i=>-mag (f n i)) L ⟨_,mem e he true⟩))
  have nj:A.p (fun n=>f n j≠0):=by
    refine A.more (A.both maxi (g.sep _ he _ hp ne)) ?_
    intro n h zz
    have d (b:Bool) : f n (e,b)=0:=by
      have a:=h.1 _ (mem e he b)
      rw [zz] at a
      unfold mag at a
      split at a <;> grind
    exact h.2 (Prod.ext (by have:=d true;simp only [f,if_true] at this;grind)
      (by have:=d false;simp [f] at this;grind))
  let k:=fun n=>(f n j)⁻¹
  have lim (v:E×Bool):∃w:K,v∈L→Follows A (fun n=>f n v*k n) w:=by
    by_cases m:v∈L
    · obtain ⟨w,a⟩:=bounded (t:=(1:K)) (x:=fun n=>f n v*k n) cp
        (A.more (A.both maxi nj) (fun n h=>narrow (by have:=h.1 _ m;grind) h.2))
      exact ⟨w,fun _=>a⟩
    exact ⟨0,fun u=>(m u).elim⟩
  obtain ⟨d,cv⟩:=Classical.axiomOfChoice lim
  have zero (b:Bool):d (p,b)=0:=by
    apply same_limit (cv _ (mem p hp b)) (Follows.fixed A 0)
    apply (agree_iff ..).mpr
    exact A.all fun n=>by unfold f;split<;>grind
  have one:d j=1:=same_limit (cv j hj) (Follows.fixed A 1)
    ((agree_iff ..).mpr (A.more nj (fun _ h=>Field.mul_inv_cancel h)))
  let z:=fun i=>(d (i,true),d (i,false))
  obtain ⟨⟨a,b⟩,hj⟩:=show ∃v:E×Bool, v=j ∧ v.1∈t from
    ⟨j,rfl,by obtain ⟨u,m,h⟩:=List.mem_flatMap.mp hj;simp at h;grind⟩
  refine ⟨z,p,k,fun u hu=>⟨cv _ (mem u hu true),?b⟩,a,hj.2,p,hp,?_⟩
  case b => simpa only [f,Bool.false_eq_true,if_false] using cv _ (mem u hu false)
  rw [←hj.1] at one
  dsimp [z]
  have:=zero true;have:=zero false
  cases b <;> grind


end
end Array101.OrderCut
#print axioms Array101.OrderCut.Sample.normalized

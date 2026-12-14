import ApertureMill101
/- Algebraic dependence in row fields gives a fixed cutoff and varying board-polynomial tests of that cutoff. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

variable {τ σ:Nat→Nat} {L M:List (Nat→K)} {g h:Nat→K} {z₀:Cloud A K}

def Active (m n:Nat) (f:ChartCoef K):Prop:=∃j∈ilist m n,f j≠0

def Valid (m:Nat) (f:ChartCoef K) (L:List K):Prop:=
  Active m L.length f ∧ script m f L=0

def fault (A:Ultra) (τ:Nat→Nat) (m:Nat) (L:List (Nat→K)) (f:Nat→ChartCoef K):Prop:=
  A.p (fun i=>Valid m (f (τ i)) (L.map (fun g=>g i)))

theorem enlarge {f:Nat→ChartCoef K} (h:fault A τ m L f) (a:m≤n):
    ∃F:Nat→ChartCoef K,fault A τ n L F:=by
  let F (q:Nat) (j:ExpKey):K:=if j∈ilist m L.length then f q j else 0
  refine ⟨F,A.more h ?_⟩
  intro i u
  obtain ⟨⟨j,k,v⟩,t⟩:=u
  rw [List.length_map] at k
  constructor
  · exact ⟨j,by rw [List.length_map];exact i_bump k a,by simp only [F,if_pos k];exact v⟩
  rw [script_pad (f:=f (τ i)) a, t]
  · intro j h;rw [List.length_map] at h;simp only [F,if_pos h]
  intro j h;rw [List.length_map] at h;simp only [F,if_neg h]

theorem gather (n:Nat) (f:ChartCoef (Cloud A K))
    (p:∀i∈ilist n L.length,fiber A τ (f i)) (v:Active n L.length f)
    (e:script n f (L.map (mk A))=0):∃F:Nat→ChartCoef K,fault A τ n L F:=by
  let u (j:ExpKey):Nat→K:=if h:j∈ilist n L.length then (p j h).choose else fun _=>0
  let F (i:Nat) (j:ExpKey):=u j i
  let v₀ (j:ExpKey):=mk A (fun i=>F (τ i) j)
  have c:∀j∈ilist n L.length,v₀ j=f j:=by
    intro j h
    have w:u j=(p j h).choose:=by simp only [u,dif_pos h]
    change mk A (rest (u j) τ)=_
    rw [w];exact (p j h).choose_spec
  obtain ⟨j,j₀,nz⟩:=v
  have p₀:A.p (fun i=>F (τ i) j≠0):=(diff_iff A (fun i=>F (τ i) j) (fun _=>0)).mp
    (show v₀ j≠0 by rw [c _ j₀];exact nz)
  have q:script n v₀ (L.map (mk A))=0:=by
    rw [script_pad (f:=f) (Nat.le_refl n),e]
    · intro j h;rw [List.length_map] at h;exact c _ h
    intro j h
    rw [List.length_map] at h
    change mk A (rest (u j) τ)=0
    rw [show u j=(fun _=>0) by simp only [u,dif_neg h]]
    rfl
  have a:=script_natural (A:=A) n L (fun i=>F (τ i))
  have g:=(agree_iff A (fun i=>script n (F (τ i)) (L.map (fun x=>x i))) (fun _=>0)).mp
      (a.symm.trans q)
  exact ⟨F,A.more (A.both p₀ g) (fun _ t=>⟨⟨j,by rw [List.length_map];exact j₀,t.1⟩,t.2⟩)⟩

theorem expose (h:¬Untied (fiber A τ) (L.map (mk A))):
    ∃m,∃F:Nat→ChartCoef K,fault A τ m L F:=by
  apply Classical.byContradiction;intro no
  apply h
  intro m f p e j q
  apply Classical.byContradiction;intro ne
  rw [List.length_map] at p q
  exact no ⟨m,gather m f p ⟨j,q,ne⟩ e⟩

theorem fault_of_dep {v:Nat→K} (p:Dep (Gen (fiber A τ) [mk A g,mk A h]) (mk A v)):
    ∃m,∃F:Nat→ChartCoef K,fault A τ m [v,g,h] F:=by
  apply expose
  intro t
  have f:Free (fiber A τ) [mk A h,mk A g,mk A v]:=Untied.free (ground _ _) t
  have q:=rank_transport (r:=[mk A g,mk A h,mk A v]) (ground _ _) f (by simp)
    (fun i z=>Gen.has _ (by simp at *;grind))
  have m:= (split_rank (l:=[mk A g,mk A h]) (r:=[mk A v]) (ground _ _) q).2
  cases m with
  | cons x _=>exact x p

theorem fault_dep (ch:Unramified K) {v:Nat→K} {f:Nat→ChartCoef K}
    (u:Free (fiber A τ) [mk A g,mk A h]) (p:fault A τ m [v,g,h] f):
    Dep (Gen (fiber A τ) [mk A g,mk A h]) (mk A v):=by
  let F:ChartCoef (Cloud A K):=fun j=>mk A (fun i=>f (τ i) j)
  apply graph_dep (n:=m) (f:=F) (ch.cloud A) (ground _ _) u
  · exact fun j _=>⟨fun n=>f n j,rfl⟩
  · obtain ⟨j,r,e⟩:=A.some (ilist m 3) (fun n j=>f (τ n) j≠0)
      (A.more p (fun _ h=>h.1))
    exact ⟨j,r,(diff_iff _ _ (fun _=>0)).mpr e⟩
  change script m F (List.map (mk A) [v,g,h])=0
  rw [script_natural (A:=A) m _ (fun i=>f (τ i))]
  exact (agree_iff A _ (fun _=>0)).mpr (A.more p (fun _ h=>h.2))

end Census

end
end Aperture101.Motion

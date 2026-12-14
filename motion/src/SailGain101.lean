import SailShort101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
open Array101.Affinity
open Array101.Abel (tags tagsClean tagsRich tagged cleanMap)

variable [Field K] {q:K} {U W : List K} {x y z w:E→K}

def Gain (U W:List K) (n d:Nat) (q:K) :=
  ∃F:List (Map K),F.Nodup ∧ n≤d*F.length ∧ ∀f∈F, f.m=q ∧ n≤d*hits U W f

structure Course (t:List E) (x y z w:E→K) (U W:List K) (q:K) (n:Nat) : Prop where
  nd : t.Nodup
  beginAt : ∀e∈t,x e∈U
  endAt : ∀e∈t,w e∈W
  xroom : U.length≤n
  yroom : (bank t y).length≤n
  zroom : (bank t z).length≤n
  nz : q≠0
  one : ∀e∈t,∀f∈t,x e=x f → y e=y f → z e=z f → e=f
  two : ∀e∈t,∀f∈t,x e=x f → y e=y f → w e=w f → e=f
  sheer : ∀e∈t,∀f∈t,y e=y f → z e=z f → w e-q*x e=w f-q*x f

theorem Course.gain (p:Course t x y z w U W q n)
    (np:0<n) (size:n^3≤d*t.length) : Gain U W n (2*d) q := by
  let g := fun e => (⟨q,w e-q*x e,p.nz⟩ : Map K)
  have eval (e:E) : (g e).atX (x e)=w e := by unfold Map.atX g; grind
  let ok := fun e => n≤2*d*hits U W (g e)
  let T := Hol.select t ok
  let L := Hol.select t (fun e=>¬ok e)
  let a := fun e => (y e,z e)
  have st:T.Sublist t := List.filter_sublist
  have sl:L.Sublist t := List.filter_sublist
  have cheap (i:K×K) : 2*d*(block L a i).length≤n := by
    by_cases em : block L a i=[]
    · simp [em]
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ em
    obtain ⟨r,l⟩ := select_in hu
    have low : 2*d*hits U W (g u)<n := Nat.lt_of_not_ge (select_in r).2
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_of_lt low)
    have transfer (e) (he:e∈block L a i) : e∈t ∧ a e=i := by
      obtain ⟨k,m⟩ := select_in he
      exact ⟨sl.subset k,m⟩
    refine charge (f:=x) (m:=Hol.select U (fun v => (g u).atX v∈W))
      ((p.nd.sublist sl).sublist sub) ?_ ?_
    · intro e he
      obtain ⟨m,r'⟩ := transfer _ he
      obtain ⟨y,z⟩ := Prod.mk.inj (l.trans r'.symm)
      have v : g u=g e := Map.ext rfl (p.sheer _ (sl.subset r) _ m y z)
      rw [v]
      exact selected.mpr ⟨p.beginAt _ m,by rw [eval];exact p.endAt _ m⟩
    intro e he f hf eq
    obtain ⟨lp,a1⟩ := transfer _ he
    obtain ⟨lq,a2⟩ := transfer _ hf
    obtain ⟨b,c⟩ := Prod.mk.inj (a1.trans a2.symm)
    exact p.one _ lp _ lq eq b c
  have low : 2*d*L.length ≤ n^3 := by
    have bound : (bank L a).length≤n*n := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul p.yroom p.zroom)
      rw [←box_length]; apply (OrderCut.nodup L a).length_le_of_subset
      intro b h
      obtain ⟨e,k,rfl⟩ := bank_in.mp h
      exact mem_box.mpr ⟨owns (sl.subset k) _,owns (sl.subset k) _⟩
    rw [←bills L a,←total_const]
    exact Nat.le_trans (total_le _ _ n (fun b _=> cheap b))
      (Nat.le_trans (Nat.mul_le_mul_right _ bound) (Nat.le_of_eq (by grind)))
  have large : n^3≤2*d*T.length := by
    have u:T.length+L.length=t.length := cntSplit t ok
    rw [←u,Nat.mul_add] at size
    rw [Nat.mul_assoc] at low ⊢
    omega
  let F := bank T g
  have bound : T.length≤F.length*(n*n) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul p.xroom p.yroom))
    rw [←box_length,←box_length]
    refine charge (f:=fun e=>(g e,x e,y e)) (p.nd.sublist st) ?_ ?_
    · intro e he
      exact mem_box.mpr ⟨owns he _,mem_box.mpr ⟨p.beginAt _ (st.subset he),owns (st.subset he) _⟩⟩
    intro e he f hf i
    obtain ⟨m,e'⟩ := Prod.mk.inj i
    obtain ⟨k,v⟩ := Prod.mk.inj e'
    exact p.two _ (st.subset he) _ (st.subset hf) k v (by rw [←eval e,m,k,eval f])
  refine ⟨F,OrderCut.nodup _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos np np)
    rw [Nat.mul_assoc (2*d),show n*(n*n)=n^3 by grind]
    exact Nat.le_trans large (Nat.mul_le_mul_left _ bound)
  intro i hi
  obtain ⟨e,he,rfl⟩ := bank_in.mp hi
  exact ⟨rfl,(select_in he).2⟩

end
end Array101.Sail
#print axioms Array101.Sail.Course.gain
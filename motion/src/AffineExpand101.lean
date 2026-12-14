import AffinePower101
/- Rebuilt. A small quotient set supplies a popular symmetric set of multipliers. -/
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {X F Y Z P : List (Map K)}
    {p q a b : Map K} {r s n d k : Nat} {x t u : K}

def shift (t : K) : Map K := ⟨1,t,Ne.symm Field.zero_ne_one⟩
def T (P : List (Map K)) (r : Nat) :=
  tidy ((Hol.select (chain P r) (fun a=>a.m=1)).map Map.c)
def L (P : List (Map K)) := tidy (P.map Map.m)

theorem shift_mem : t∈T P r ↔ shift t∈chain P r := by
  unfold T
  rw [mem_tidy, List.mem_map]
  constructor
  · rintro ⟨a,e,h⟩
    obtain ⟨w,m⟩ := select_in e
    rwa [←show a=shift t from Map.ext m h]
  exact fun h => ⟨_,selected.mpr ⟨h,rfl⟩,rfl⟩

theorem entered (h : a∈P) : a.m∈L P := mem_tidy.mpr (List.mem_map.mpr ⟨a,h,rfl⟩)
theorem present (h : x∈L P) : ∃a∈P,a.m=x := List.mem_map.mp (mem_tidy.mp h)
def lift (P : List (Map K)) (x : K) :=
  if h:x∈L P then (present h).choose else (1:Map K)
theorem rises (h : x∈L P) : lift P x∈P ∧ (lift P x).m=x := by
  unfold lift; rw [dif_pos h]; exact (present h).choose_spec

theorem translates (p : Map K) (x : K) : p*shift x*p⁻¹=shift (p.m*x) := by
  apply Map.cancel_right (a:=p)
  rw [Map.undo_right]
  apply Map.equal
  intro i
  rw [Map.eval_mul,Map.eval_mul]
  unfold Map.atX shift; simp only; grind

theorem translate_sum (u t : K) : shift u*shift t=shift (u+t) := by
  apply Map.equal
  intro i
  rw [Map.eval_mul]
  unfold Map.atX shift; simp only; grind

theorem coefficient_box (r : Nat) (P : List (Map K)) :
    (L P).length*(T P r).length ≤ (chain P (1+r)).length := by
  rw [←box_length]
  let tag := fun w : K×K => lift P w.1*shift w.2
  refine charge (f:=tag) (cleanBox (clean _) (clean _)) ?_ ?_
  · intro v hv
    obtain ⟨f,g⟩ := mem_box.mp hv
    exact join_chain (first (rises f).1) (shift_mem.mp g)
  intro v hv w hw eq
  have b := congrArg Map.m eq
  unfold tag at b eq
  rw [Map.scale,Map.scale,(rises (mem_box.mp hv).1).2,(rises (mem_box.mp hw).1).2] at b
  change v.1*1=w.1*1 at b
  have h : v.1=w.1 := by grind
  rw [h] at eq
  exact Prod.ext h (congrArg Map.c (Map.cancel_left eq))

theorem pack_count (np : P.Nodup) (hp : (1:Map K)∈P) (symm : ∀a∈P,a⁻¹∈P) :
    P.length ≤ (L P).length*(T P 4).length := by
  let v := fun a : Map K => lift P a.m
  let tag := fun a : Map K => (a.m,(a*(v a)⁻¹).c)
  have form (a : Map K) (e : a∈P) : a*(v a)⁻¹=shift (tag a).2 := by
    have h : (a*(v a)⁻¹).m=(1:K) := by
      rw [Map.scale]
      change a.m * (lift P a.m).m⁻¹=1
      rw [(rises (entered e)).2,Field.mul_inv_cancel a.nz]
    exact Map.ext h rfl
  rw [←box_length]
  refine charge (f:=tag) np ?_ ?_
  · intro a ha
    refine mem_box.mpr ⟨entered ha,shift_mem.mpr ?_⟩
    rw [←form a ha]
    have b := join_chain (first ha) (first (symm _ (rises (entered ha)).1))
    simpa only [Map.mul_one] using join_chain b (unit_mem hp 2)
  intro a ha b hb eq
  have q : a.m=b.m := congrArg Prod.fst eq
  have e := (form a ha).trans ((congrArg (fun z=>shift z.2) eq).trans (form b hb).symm)
  unfold v at e
  rw [q] at e
  exact Map.cancel_right e

structure Core (P Y : List (Map K)) (b : Map K) (n k : Nat) : Prop where
  unit : (1:Map K)∈P
  push : ∀y∈Y,y*b⁻¹∈P
  count : P.length≤(L P).length*(T P 4).length
  expand : (L P).length*(T P 10).length≤k^11*n
  add : ∀{x t u : K},x∈L P → t∈T P 4 → u∈T P 4 → x*t+u∈T P 10
  defect : ∀{a p},a∈P→p∈P→a*p≠p*a→∃x∈T P 4,x≠0

attribute [local irreducible] chain
theorem make (np : P.Nodup) (hp : (1:Map K)∈P) (symm : ∀a∈P,a⁻¹∈P)
    (push : ∀y∈Y,y*b⁻¹∈P) (small : (chain P 11).length≤k^11*n) : Core P Y b n k := by
  refine ⟨hp,push,pack_count np hp symm,Nat.le_trans (coefficient_box 10 P) small,?_,?_⟩
  · intro m t u a b c
    apply shift_mem.mpr
    obtain ⟨f,v,rfl⟩ := present a
    rw [←translate_sum,←translates]
    have ok := join_chain (join_chain (join_chain (first v) (shift_mem.mp b)) (first (symm _ v)))
      (shift_mem.mp c)
    rw [show (1:Nat)+4+1+4=10 from rfl] at ok
    exact ok
  intro a p ha hp ne
  let q := a*p*a⁻¹*p⁻¹
  have l : q.m=1 := by
    have e := Field.mul_inv_cancel a.nz
    have h := Field.mul_inv_cancel p.nz
    change a.m*p.m*a.m⁻¹*p.m⁻¹=1
    grind
  have h : q=shift q.c := Map.ext l rfl
  refine ⟨q.c,shift_mem.mpr ?_,fun z=>ne ?_⟩
  · rw [←h]
    have ok := join_chain (join_chain (join_chain (first ha) (first hp)) (first (symm _ ha)))
      (first (symm _ hp))
    rw [show (1:Nat)+1+1+1=4 from rfl] at ok
    exact ok
  have e : q=1 := Map.ext l z
  have m := congrArg (fun t : Map K => t*p*a) e
  simpa only [q,Map.undo_right,Map.one_mul] using m

theorem central (nx : X.Nodup) (xn : X.length≤n) (sz : n≤d*X.length)
    (np : 0<n) (kp : 0<k) (qn : (quot X).length≤k*n) :
    ∃P Y b, Y.Sublist X ∧ n≤stripFee (k*d)*Y.length ∧ Core P Y b n (lineFee (k*d)*k) := by
  let U := quot X
  let R := fun a z : Map K => a*z∈X
  have rich (a : Map K) (ha : a∈X) : X.length≤count U (R a) := by
    refine charge (f:=fun i=>a⁻¹*i) (m:=Hol.select U (R a)) nx ?_
      (fun _ _ _ _ e=>Map.cancel_left e)
    exact fun i hi => selected.mpr ⟨quotient_mem.mpr ⟨a,ha,i,hi,rfl⟩,by
      unfold R;rw [Map.undo];exact hi⟩
  have m : X.length*X.length≤mass X U R := by
    rw [←total_flat]; exact total_mono _ rich
  let e := k*d
  have le : n≤k*n := Nat.le_mul_of_pos_left _ kp
  have w : k*n≤e*X.length := Nat.le_trans (Nat.mul_le_mul_left _ sz) (Nat.le_of_eq (Nat.mul_assoc ..).symm)
  have dense : k*n*(k*n)≤e*e*mass X U R := by
    exact Nat.le_trans (Nat.mul_le_mul w w)
      (Nat.le_trans (show e*X.length*(e*X.length)≤e*e*(X.length*X.length) by grind)
        (Nat.mul_le_mul_left _ m))
  let r := bad U R (k*n) (lineFee e)
  obtain ⟨W,o,level,_,weak⟩ := hub (Nat.le_trans xn le) qn (Nat.mul_pos kp np) dense
  have wp : 0<W.length := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np (Nat.le_trans le level))
  have xg : 0<X.length := Nat.lt_of_lt_of_le wp o.length_le
  have rr : W.length≤2*(rim W r).length := rimRich wp weak
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le wp rr)))
  let Y := Hol.select W (fun y=>¬r b y)
  have hy : W.length≤2*Y.length := by
    have i : 4*count W (r b)≤W.length := (select_in hb).2
    have l := cntSplit W (r b)
    change W.length≤2*count W (fun y=>¬r b y)
    omega
  have yl : n≤stripFee e*Y.length := by
    refine Nat.le_trans le (Nat.le_trans level
      (Nat.le_trans (Nat.mul_le_mul_left _ hy) ?_))
    change hubFee e * _ ≤ 2*hubFee e*_
    grind
  let P := tidy (1 :: (Y.map (fun y=>y*b⁻¹) ++ Y.map (fun y=>b*y⁻¹)))
  have id : (1:Map K)∈P := by simp [P]
  have l (y) (h : y∈Y) : y*b⁻¹∈P := by
    exact mem_tidy.mpr (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨y,h,rfl⟩)))
  have f (y) (h : y∈Y) : b*y⁻¹∈P := by
    exact mem_tidy.mpr (.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨y,h,rfl⟩)))
  have decomp (p) (hp : p∈P) : p=1 ∨ (∃y∈Y,y*b⁻¹=p) ∨ (∃y∈Y,b*y⁻¹=p) := by
    simpa only [P,mem_tidy,List.mem_cons,List.mem_append,List.mem_map] using hp
  have swap (a v : Map K) : (a*v⁻¹)⁻¹=v*a⁻¹ := by
    apply Map.cancel_left (a:=a*v⁻¹)
    rw [Map.reduce,←Map.assoc,Map.undo_right,Map.reduce]
  have symm (p) (hp : p∈P) : p⁻¹∈P := by
    rcases decomp _ hp with rfl|⟨y,h,rfl⟩|⟨y,h,rfl⟩
    · simpa only [Map.one_mul] using
        (show (1:Map K)*(1:Map K)⁻¹ ∈ P by rw [Map.reduce];exact id)
    · rw [swap];exact f y h
    rw [swap];exact l y h
  have fee (p) (hp : p∈P) : n≤lineFee e*(reps X p).length := by
    have bound (y) (h : y∈Y) : n≤lineFee e*(common U R b y).length :=
      Nat.le_trans le (Nat.le_of_not_lt (select_in h).2)
    have cleanU (y) : (common U R b y).Nodup := (clean _).filter _
    rcases decomp _ hp with rfl|⟨y,h,rfl⟩|⟨y,h,rfl⟩
    · obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
        (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np yl)))
      refine Nat.le_trans (bound y h) (Nat.mul_le_mul_left _
        (charge (f:=fun z=>b*z) (cleanU y) ?_ (fun _ _ _ _ eq=>Map.cancel_left eq)))
      intro z hz
      have a := (select_in hz).2.1
      exact selected.mpr ⟨a,by rw [Map.one_mul];exact a⟩
    · refine Nat.le_trans (bound y h) (Nat.mul_le_mul_left _
        (charge (f:=fun z=>b*z) (cleanU y) ?_ (fun _ _ _ _ eq=>Map.cancel_left eq)))
      intro z hz
      obtain ⟨_,j,i⟩ := select_in hz
      exact selected.mpr ⟨j,by rw [←Map.assoc,Map.undo_right];exact i⟩
    refine Nat.le_trans (bound y h) (Nat.mul_le_mul_left _
      (charge (f:=fun z=>y*z) (cleanU y) ?_ (fun _ _ _ _ eq=>Map.cancel_left eq)))
    intro z hz
    obtain ⟨_,j,i⟩ := select_in hz
    exact selected.mpr ⟨i,by rw [←Map.assoc,Map.undo_right];exact j⟩
  exact ⟨P,Y,b,List.Sublist.trans List.filter_sublist o,yl,
    make (clean _) id symm l (power_fee nx xg xn qn fee 11)⟩

end
end Array101.Affinity
#print axioms Array101.Affinity.central

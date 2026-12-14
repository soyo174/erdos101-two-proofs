import AffineSeats101
import AbelStack101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel Array101.Abel.Palette
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K]
  {U V : List K} {F : List (Map K)} {a b : Map K} {n d : Nat}

variable {F W B : List (Map K)} {k : Nat}

def quot (F : List (Map K)) :=
  tidy ((box F F).map (fun p => p.1⁻¹*p.2))

theorem quotient_mem {z : Map K} :
    z∈quot F ↔ ∃a∈F, ∃b∈F, a⁻¹*b=z := by
  simp only [quot,mem_tidy,List.mem_map,mem_box]
  constructor
  · rintro ⟨p,⟨u,v⟩,e⟩
    exact ⟨_,u,_,v,e⟩
  rintro ⟨x,u,y,v,e⟩
  exact ⟨(x,y),⟨u,v⟩,e⟩

theorem rep (T : List (Map K)) (ok : Map K → Map K → Map K → Prop)
    (live : ∀x∈T, ∃a b, ok x a b) :
    ∃w : Map K → Map K × Map K, ∀x∈T, ok x (w x).1 (w x).2 := by
  have q (x : Map K) : ∃w : Map K × Map K, x∈T → ok x w.1 w.2 := by
    by_cases hx : x∈T
    · obtain ⟨a,b,o⟩ := live _ hx
      exact ⟨(a,b),fun _ => o⟩
    exact ⟨(1,1),fun h => (hx h).elim⟩
  exact Classical.axiomOfChoice q

theorem bridge_cover {r : Map K → Map K → Prop} (nw : W.Nodup)
    (ok : ∀x∈W,∀y∈W,¬r x y → x⁻¹*y∈B) :
    (quot (rim W r)).length*W.length ≤ 2*(B.length*B.length) := by
  let X := rim W r
  let T := quot X
  obtain ⟨w,q⟩ := rep T (fun z x y => x∈X ∧ y∈X ∧ x⁻¹*y=z) (by
    intro z hz
    obtain ⟨x,u,y,v,e⟩ := quotient_mem.mp hz
    exact ⟨x,y,u,v,e⟩)
  let R := tags T (fun z => bridge W r (w z).1 (w z).2)
  have nd : R.Nodup := tagsClean (clean _) (fun _ _ => nw.filter _)
  have lower : T.length*W.length ≤ 2*R.length :=
    tagsRich fun _ h => bridgeRich (q _ h).1 (q _ h).2.1
  refine Nat.le_trans lower (Nat.mul_le_mul_left _ ?_)
  rw [← box_length]
  let pay := fun p : Map K × Map K => ((w p.1).1⁻¹*p.2,(w p.1).2⁻¹*p.2)
  have both {p} (h : p∈R) : pay p∈box B B ∧ (pay p).1*(pay p).2⁻¹=p.1 := by
    obtain ⟨z,a⟩ := tagged.mp h
    obtain ⟨l,v,e⟩ := q _ z
    obtain ⟨i,j,k⟩ := select_in a
    refine ⟨mem_box.mpr ⟨ok _ (select_in l).1 _ i j,ok _ (select_in v).1 _ i k⟩,?_⟩
    apply Map.cancel_right (a:=(pay p).2)
    rw [Map.undo_right]
    change (w p.1).1⁻¹*p.2=p.1*((w p.1).2⁻¹*p.2)
    exact (show (w p.1).1⁻¹*p.2=(w p.1).1⁻¹*(w p.1).2*((w p.1).2⁻¹*p.2)
      from (Map.join ..).symm).trans (by rw [e])
  refine charge nd (fun _ h => (both h).1) ?_
  intro p h v k e
  have a : p.1=v.1 := by rw [←(both h).2,e,(both k).2]
  have i := congrArg Prod.fst e
  change (w p.1).1⁻¹*p.2=(w v.1).1⁻¹*v.2 at i
  rw [a] at i
  exact Prod.ext a (Map.cancel_left i)

def income (U : List K) (f : Map K) (v : K) := f⁻¹.atX v∈U

theorem revenue (nu : U.Nodup) (f : Map K) : hits U V f ≤ count V (income U f) := by
  let l := Hol.select U (fun i => f.atX i∈V)
  have nd : l.Nodup := nu.filter _
  refine charge (f:=f.atX) (m:=Hol.select V (income U f)) nd ?_
    (fun _ _ _ _ h => Map.injective h)
  intro i h
  obtain ⟨y,x⟩ := select_in h
  exact selected.mpr ⟨x,by unfold income;rw [Map.undo_at];exact y⟩

theorem joint_income (nv : V.Nodup) (f g : Map K) :
    (common V (income U) f g).length ≤ hits U U (f⁻¹*g) := by
  let l := common V (income U) f g
  have nd : l.Nodup := nv.filter _
  refine charge (f:=g⁻¹.atX) (m:=Hol.select U (fun i => (f⁻¹*g).atX i∈U)) nd ?_
    (fun _ _ _ _ h => Map.injective h)
  intro i h
  obtain ⟨_,x,y⟩ := select_in h
  exact selected.mpr ⟨y,by rw [Map.eval_mul,Map.reduce_at];exact x⟩

def hubFee (d : Nat) := 2*(2*(d*d))
def lineFee (d : Nat) := commonFee (hubFee d)
def stripFee (d : Nat) := 2*hubFee d
def quotientFee (d : Nat) := hubFee d * 2 * denseCap (lineFee d) * denseCap (lineFee d)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem strong_subset (nu : U.Nodup) (nv : V.Nodup) (nf : F.Nodup) (dp : 0<d)
    (un : U.length≤n) (vn : V.length≤n) (fn : F.length≤n)
    (wide : 6*lineFee d≤n) (size : n≤d*F.length)
    (rich : ∀f∈F, n≤d*hits U V f) :
    ∃X : List (Map K), X.Sublist F ∧ n ≤ stripFee d*X.length ∧
      (quot X).length ≤ quotientFee d * n := by
  have hp : 0<hubFee d := by unfold hubFee;have := Nat.mul_pos dp dp;omega
  have lp : 0<lineFee d := by unfold lineFee commonFee; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) hp) hp
  have np : 0<n := by omega
  let r := bad V (income U) n (lineFee d)
  have m : F.length*n ≤ d*mass F V (income U) := by
    rw [←total_flat]
    unfold mass;rw [←total_const]
    exact total_mono _ fun _ h => Nat.le_trans (rich _ h) (Nat.mul_le_mul_left _ (revenue nu _))
  have dense : n*n ≤ d*d*mass F V (income U) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ size)
      ((Nat.mul_assoc d F.length n).symm ▸ Nat.mul_le_mul_left d m)
  obtain ⟨W,o,w,_,weak⟩ := hub fn vn np dense
  let X := rim W r
  have wp : 0<W.length := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np w)
  have xl : W.length ≤ 2*X.length := rimRich wp weak
  let l := Hol.select (box W W) (fun p => ¬r p.1 p.2)
  let B := tidy (l.map fun p => p.1⁻¹*p.2)
  have entry (x : Map K) (a : x∈W) (y : Map K) (b : y∈W) (h : ¬r x y) :
      x⁻¹*y∈B := mem_tidy.mpr (List.mem_map.mpr ⟨(x,y),selected.mpr ⟨mem_box.mpr ⟨a,b⟩,h⟩,rfl⟩)
  have ok (f : Map K) (a : f∈B) : n ≤ lineFee d*hits U U f := by
    obtain ⟨p,q,rfl⟩ := List.mem_map.mp (mem_tidy.mp a)
    exact Nat.le_trans (Nat.le_of_not_lt (select_in q).2)
      (Nat.mul_le_mul_left _ (joint_income nv _ _))
  have bs : B.length ≤ denseCap (lineFee d)*n := linear un un nu (clean _) lp wide ok
  refine ⟨X,List.Sublist.trans List.filter_sublist o,?_,?_⟩
  · exact Nat.le_trans w (Nat.le_trans (Nat.mul_le_mul_left _ xl) (by unfold stripFee hubFee;grind))
  apply Nat.le_of_mul_le_mul_right _ np
  have rate : (quot X).length*W.length ≤ 2*(B.length*B.length) := bridge_cover (nf.sublist o) entry
  calc
    _ ≤ (quot X).length*(hubFee d*W.length) := Nat.mul_le_mul_left _ w
    _ = hubFee d*((quot X).length*W.length) := by grind
    _ ≤ hubFee d*(2*(denseCap (lineFee d)*n*(denseCap (lineFee d)*n))) :=
      Nat.mul_le_mul_left _ (Nat.le_trans rate (Nat.mul_le_mul_left _ (Nat.mul_le_mul bs bs)))
    _ = _ := by unfold quotientFee; grind

end
end Array101.Affinity
#print axioms Array101.Affinity.strong_subset

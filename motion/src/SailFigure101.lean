import SailGate101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}

structure Figure (K:Type) where
  A : K
  B : K
  C : K
  G : K
  H : K

def sample (a b c:E→V) (y:V→K) (z:E×E) : Figure K :=
  ⟨y (a z.1), y (b z.1),y (c z.1), y (a z.2), y (b z.2)⟩

def figures (t:List E) (a b c:E→V) (x y:V→K) (X:K) (e:E) :=
  bank (fleet t a b c x y X e) (sample a b c y)

structure Cargo (t:List E) (a b c:E→V) (x y:V→K) (X:K) (e:E) (p:E×E) : Prop where
  left : p.1∈t
  right : p.2∈t
  meet : sky x y (c p.1)=sky x y (c p.2)
  ax : x (a p.1)=x (a e)
  bx : x (b p.1)=x (b e)
  cx : x (c p.1)=x (c e)
  gx : x (a p.2)=X

variable {p q:E×E}

theorem cargo (g:Latin t a b c x) (he:e∈t) (hp:p∈fleet t a b c x y X e) :
    Cargo t a b c x y X e p := by
  obtain ⟨n,i⟩:=select_in hp
  obtain ⟨u,v,m,r⟩:=alongside.mp n
  obtain ⟨a,b⟩:=Prod.mk.inj i
  exact ⟨u,v,m,a,b,g.ab _ u _ he a b,r⟩

theorem Cargo.same (p₁:Cargo t a b c x y X e p) (p₂:Cargo t a b c x y X e q)
    (g:Latin t a b c x) : x (b p.2)=x (b q.2) := by
  refine g.ac _ p₁.right _ p₂.right (p₁.gx.trans p₂.gx.symm) ?_
  exact (congrArg Prod.fst p₁.meet).symm.trans
    ((p₁.cx.trans p₂.cx.symm).trans (congrArg Prod.fst p₂.meet))

abbrev basket (s:List V) (x y:V→K) (i:V) := block s (sky x y) (sky x y i)

theorem Tower.rarity (z:Tower s t a b c x y d m h) (he:e∈t) (X:K)
    (u:Figure K) :
    (block (fleet t a b c x y X e) (sample a b c y) u).length ≤ h^4 := by
  let Q:=block (fleet t a b c x y X e) (sample a b c y) u
  by_cases emp:Q=[]
  · change Q.length≤_;simp [emp]
  obtain ⟨p,hp⟩:=List.exists_mem_of_ne_nil _ emp
  have v:=cargo z.colour he (select_in hp).1
  let F:=fun z:E×E=>(a z.1,b z.1,a z.2,b z.2)
  let P:=box (basket s x y (a p.1)) (box (basket s x y (b p.1))
    (box (basket s x y (a p.2)) (basket s x y (b p.2))))
  have size:P.length≤h^4 := by
    unfold P basket
    rw [box_length,box_length,box_length]
    exact Nat.le_trans (Nat.mul_le_mul (z.heights.one.high _ v.left)
     (Nat.mul_le_mul (z.heights.two.high _ v.left)
      (Nat.mul_le_mul (z.heights.one.high _ v.right) (z.heights.two.high _ v.right))))
     (Nat.le_of_eq (by grind))
  have ns:Q.Nodup:=((z.clean X).sublist sub).sublist sub
  refine Nat.le_trans (charge (f:=F) ns ?_ ?_) size
  · intro q hq
    have r:=cargo z.colour he (select_in hq).1
    have eq:sample a b c y q=sample a b c y p:=
      (select_in hq).2.trans (select_in hp).2.symm
    exact mem_box.mpr ⟨picked.mpr ⟨z.frame.ka _ r.left,
      Prod.ext (r.ax.trans v.ax.symm) (congrArg Figure.A eq)⟩,mem_box.mpr
      ⟨picked.mpr ⟨z.frame.kb _ r.left,Prod.ext (r.bx.trans v.bx.symm) (congrArg Figure.B eq)⟩,
       mem_box.mpr ⟨picked.mpr ⟨z.frame.ka _ r.right,
         Prod.ext (r.gx.trans v.gx.symm) (congrArg Figure.G eq)⟩,
       picked.mpr ⟨z.frame.kb _ r.right,
         Prod.ext (r.same v z.colour) (congrArg Figure.H eq)⟩⟩⟩⟩
  intro q hq i hi eq
  have r:=cargo z.colour he (select_in hq).1
  have u:=cargo z.colour he (select_in hi).1
  obtain ⟨m,w⟩:=Prod.mk.inj eq
  obtain ⟨n,o⟩:=Prod.mk.inj w
  obtain ⟨s₁,s₂⟩:=Prod.mk.inj o
  exact Prod.ext (z.frame.ab _ r.left _ u.left m n) (z.frame.ab _ r.right _ u.right s₁ s₂)

def rate (d:Nat):=2*d^9
theorem Tower.plenty (z:Tower s t a b c x y d m h) (he:e∈t)
    (good:m^3*h≤2*d^6*(fleet t a b c x y X e).length) :
    (d*m/h)^3≤rate d*(figures t a b c x y X e).length := by
  have w:(fleet t a b c x y X e).length≤(figures t a b c x y X e).length*h^4:=by
    rw [←bills _ (sample a b c y)]
    exact total_le _ _ _ (fun u _=>z.rarity he X u)
  have r := Nat.pow_le_pow_left (Nat.div_mul_le_self (d*m) h) 3
  have t := Nat.le_trans good (Nat.mul_le_mul_left _ w)
  have f := Nat.mul_le_mul_left (d^3) t
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos z.hp (n:=4))
  unfold rate
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans (Nat.mul_le_mul_right h r)
    (Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans f (Nat.le_of_eq (by grind)))))

end
end Array101.Sail
#print axioms Array101.Sail.Tower.plenty
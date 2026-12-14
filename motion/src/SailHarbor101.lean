import SailMenu101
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

def peers (t:List E) (f:E→H) := Hol.select (box t t) (fun z => f z.1=f z.2)

theorem estimate (t:List E) (f:E→H) :
    t.length^2 ≤ (bank t f).length*(peers t f).length := by
  let S:=bank t f
  have v := Abel.Palette.cs S (fun x => count t (fun e => f e=x))
  have m : total S (fun x => count t (fun e => f e=x))=t.length := bills t f
  rw [m,boxes t S (fun x e => f e=x) (fun x e => f e=x)] at v
  rw [Nat.pow_two]
  refine Nat.le_trans v (Nat.mul_le_mul_left _ ?_)
  rw [Abel.Palette.double t (fun i j=>count S (fun x => f i=x ∧ f j=x))]
  change _ ≤ count _ _
  rw [count_total]
  refine total_mono _ fun z _ => ?_
  by_cases h : f z.1=f z.2
  · rw [show yes (f z.1=f z.2)=1 from if_pos h]
    exact Abel.Palette.singleton (i:=f z.1) (OrderCut.nodup _ _) (fun _ h => h.1.symm)
  have empty : Hol.select S (fun x => f z.1=x ∧ f z.2=x)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨i,j⟩ := (select_in hx).2
    exact h (i.trans j.symm)
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length empty)) (Nat.zero_le _)

def friends (t:List E) (c:E→V) (x y:V→K) := peers t (fun e=>sky x y (c e))
def berth (t:List E) (a c:E→V) (x y:V→K) (X:K) :=
  block (friends t c x y) (fun p=>x (a p.2)) X

theorem alongside {p:E×E} :
    p∈berth t a c x y X ↔ p.1∈t ∧ p.2∈t ∧ sky x y (c p.1)=sky x y (c p.2) ∧ x (a p.2)=X := by
  unfold berth friends peers block
  rw [selected,selected,mem_box]
  exact ⟨fun h=>⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,fun h=>⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩⟩

theorem Tower.clean (z:Tower s t a b c x y d m h) (X:K) :
    (berth t a c x y X).Nodup := ((cleanBox z.frame.nd z.frame.nd).filter _).filter _

theorem Tower.anchor (z:Tower s t a b c x y d m h) :
    ∃X:K,s.length^2*(m*h)≤d^4*(berth t a c x y X).length := by
  let A:=cols t a x
  let C:=cols t c (sky x y)
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos z.tp
  have ap:0<A.length:=List.length_pos_of_mem (owns he (fun e=>x (a e)))
  obtain ⟨X,_,top⟩:=Abel.maximum (fun X=>(berth t a c x y X).length) ap
  refine ⟨X,?_⟩
  have q : (friends t c x y).length ≤ A.length*(berth t a c x y X).length := by
    refine Nat.le_trans ?_ (total_le _ _ _ top)
    apply OrderCut.complete
    intro p hp
    exact owns (mem_box.mp (select_in hp).1).2 (fun e => x (a e))
  have t2 : t.length^2 ≤ C.length*(A.length*(berth t a c x y X).length) :=
    Nat.le_trans (estimate _ _) (Nat.mul_le_mul_left _ q)
  have u := Nat.pow_le_pow_left z.den 2
  rw [Nat.mul_pow] at u
  have v := Nat.le_trans u (Nat.mul_le_mul_left _ t2)
  have η: C.length*h * (A.length*m)≤d*s.length*(d*s.length) :=
    Nat.mul_le_mul z.heights.three.thin z.θ.one.thin
  let L := (berth t a c x y X).length
  have r := Nat.mul_le_mul_left (d^2*L) η
  have j := Nat.mul_le_mul_right (m*h) v
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos z.np (n:=2))
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans j
    (Nat.le_trans (Nat.le_of_eq (by unfold L;grind)) (Nat.le_trans r (Nat.le_of_eq (by unfold L;grind)))))

theorem Tower.capacity (z:Tower s t a b c x y d m h) (X:K) (e:E) :
    (block (berth t a c x y X) Prod.fst e).length ≤ m*h := by
  let T := block (berth t a c x y X) Prod.fst e
  by_cases em:T=[]
  · change T.length≤_;rw [em];simp
  obtain ⟨p,hp⟩:=List.exists_mem_of_ne_nil _ em
  obtain ⟨u,_⟩:=select_in hp
  obtain ⟨_,b₀,v₀,x₀⟩:=alongside.mp u
  refine Nat.le_trans ?_ (Nat.mul_le_mul (z.θ.one.high _ b₀) (z.heights.three.high _ b₀))
  unfold fiber
  rw [←box_length]
  refine charge (f:=fun k:E×E => (a k.2,c k.2)) ((z.clean X).sublist sub) ?_ ?_
  · intro q hq
    obtain ⟨k,i⟩:=select_in hq
    obtain ⟨_,m,r,y⟩:=alongside.mp k
    have h:p.1=q.1:=(select_in hp).2.trans i.symm
    refine mem_box.mpr ⟨picked.mpr ⟨z.frame.ka _ m,y.trans x₀.symm⟩,
      picked.mpr ⟨z.frame.kc _ m,?_⟩⟩
    rw [←v₀,h,r]
  intro i hi j hj e
  obtain ⟨u,p⟩:=select_in hi
  obtain ⟨v,q⟩:=select_in hj
  obtain ⟨a,b⟩:=Prod.mk.inj e
  exact Prod.ext (p.trans q.symm) (z.frame.ac _ (alongside.mp u).2.1 _ (alongside.mp v).2.1 a b)

end
end Array101.Sail
#print axioms Array101.Sail.Tower.anchor
#print axioms Array101.Sail.Tower.capacity
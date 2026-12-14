import PalmCharge101
namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1500000
variable {V H:Type} {s l r:List H} {z:H→V→Prop} {a b c d:List V}
  {R:V→V→Prop} {x:V} {k m:Nat}

theorem Side.last (h:Side z s l R a b) (n:s.Nodup) (e:s=l++r) :
    Side z s r (fun i j=>¬R i j) a b := by
  subst s
  intro i hi j hj p hp y w
  change (¬R i j)↔p∈r
  rw [h i hi j hj p hp y w]
  exact ⟨fun u=>(List.mem_append.mp hp).resolve_left u,fun k j=>(List.nodup_append.mp n).2.2 p j p k rfl⟩

theorem Side.costed {w:H→Nat} (h:Side z s l R a b) (p:Simple s z a b) (n:s.Nodup)
    (u:l.Sublist s) (fee:∀q∈s,w q≤rent z a b q) : total l w≤pairs a b R := by
  refine Nat.le_trans (total_mono l (fun q i=>fee q (u.subset i))) ?_
  rw [←sum_seen]
  exact total_mono a fun _ i=>h.left p n u i

namespace Partition
variable {p:Partition V H} {P:Family} {N:Nat}

def width (p:Partition V H) := p.a.length+p.b.length+p.c.length+p.d.length
def due (p:Partition V H) (m:Nat) := cost m p.a.length p.b.length p.c.length p.d.length
def owed (p:Partition V H) (m:Nat) (q:H) :=
  cost m (count p.a (p.z q)) (count p.b (p.z q)) (count p.c (p.z q)) (count p.d (p.z q))

structure CoversMass (p:Partition V H) : Prop where
  ac : ∀q∈p.s,p.w q≤rent p.z p.a p.c q
  bd : ∀q∈p.s,p.w q≤rent p.z p.b p.d q

theorem Legal.balance (h:p.Legal P N) :total p.s p.piece≤p.value:=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h.one
  unfold piece
  simp only [ledger,total_plus,value]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (ab.fund h.nd) (ac.fund h.nd))
      (ad.fund h.nd)) (bc.fund h.nd)) (bd.fund h.nd)) (cd.fund h.nd)

theorem dues (p:Partition V H) (m:Nat) :
    total p.s (p.owed m)=unit m*total p.s p.piece+
      levy p.z p.s p.a p.b p.d m+levy p.z p.s p.d p.c p.a m+
      levy p.z p.s p.d p.a p.b m+levy p.z p.s p.b p.d p.a m+
      levy p.z p.s p.c p.a p.d m := by
  unfold owed piece
  simp only [cost,levy,total_plus,total_const]

theorem Legal.audit (h:p.Legal P N) (m:Nat) :
    total p.s (p.owed m)≤p.due m := by
  have H₀:=Nat.mul_le_mul_left (unit m) h.balance
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h.one
  have a₁:=(bill ab ad h.nd m).1
  have a₂:=(bill cd.turn ad.turn h.nd m).1
  have a₃:=(bill ad.turn bd.turn h.nd m).1
  have a₄:=(bill bd ab.turn h.nd m).1
  have a₅:=(bill ac.turn cd h.nd m).1
  rw [dues]
  unfold due cost
  change unit m*total p.s p.piece+_+_+_+_+_≤unit m*p.value+_+_+_+_+_
  omega

theorem Legal.split_cap (h:p.Legal P N) (f:p.CoversMass) (pm:0<m)
    (near:p.due m≤total p.s (p.owed m)+p.value) (e:p.s=l++r) :
    m*(total l p.w*total r p.w)≤5*p.width*(p.width*(p.value+p.width*p.width)+m) := by
  have H₀:=Nat.mul_le_mul_left (unit m) h.balance
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=h.one
  obtain ⟨A,a'⟩:=bill ab ad h.nd m
  obtain ⟨B,b'⟩:=bill cd.turn ad.turn h.nd m
  obtain ⟨C,c'⟩:=bill ad.turn bd.turn h.nd m
  obtain ⟨D,d'⟩:=bill bd ab.turn h.nd m
  obtain ⟨E,e'⟩:=bill ac.turn cd h.nd m
  rw [dues] at near
  unfold due cost at near
  change unit m*p.value+_+_+_+_+_≤_ at near
  obtain ⟨R,cons,AB,AC,AD,BC,BD,CD⟩:=h.order l r e
  have left:=AC.costed ac h.nd (e.symm ▸ List.sublist_append_left l r) f.ac
  have right:=(BD.last h.nd e).costed bd h.nd (e.symm ▸ List.sublist_append_right l r) f.bd
  have Q₁:=discrepancy AB AD ab ad h.nd e m p.value p.width pm (by unfold width;omega)
    (by intro i j;have:=a' i j;omega)
  have Q₂:=discrepancy CD.turn AD.turn cd.turn ad.turn h.nd e m p.value p.width pm
    (by unfold width;omega) (by intro i j;have:=b' i j;omega)
  have Q₃:=discrepancy AD.turn BD.turn ad.turn bd.turn h.nd e m p.value p.width pm
    (by unfold width;omega) (by intro i j;have:=c' i j;omega)
  have Q₄:=discrepancy BD AB.turn bd ab.turn h.nd e m p.value p.width pm
    (by unfold width;omega) (by intro i j;have:=d' i j;omega)
  have Q₅:=discrepancy AC.turn CD ac.turn cd h.nd e m p.value p.width pm
    (by unfold width;omega) (by intro i j;have:=e' i j;omega)
  have H:=Nat.le_trans (Nat.mul_le_mul left right) (rigid cons Q₁ Q₂ Q₃ Q₄ Q₅)
  let G:=p.width*(p.value+p.width*p.width)+m
  have bd {a b:Nat} (i:a≤p.width) (j:b≤p.width) :
      m*(a*(p.width*(p.value+b*p.width)/m+1))≤p.width*G:=by
    have ep:=Nat.mul_div_le (p.width*(p.value+b*p.width)) m
    have low:=Nat.mul_le_mul_left p.width (Nat.add_le_add_left (Nat.mul_le_mul_right p.width j) p.value)
    rw [Nat.mul_left_comm m a,Nat.mul_add,Nat.mul_one]
    exact Nat.mul_le_mul i (Nat.add_le_add_right (Nat.le_trans ep low) _)
  have u:p.a.length≤p.width:=by unfold width;omega
  have v:p.b.length≤p.width:=by unfold width;omega
  have w:p.c.length≤p.width:=by unfold width;omega
  have t:p.d.length≤p.width:=by unfold width;omega
  refine Nat.le_trans (Nat.mul_le_mul_left m H) ?_
  simp only [Nat.mul_add m]
  have:=bd w u;have:=bd v t;have:=bd w t;have:=bd w v;have:=bd v w
  change _≤5*p.width*G
  rw [Nat.mul_assoc 5]
  omega

end Partition
end
end Array101.OrderCut
#print axioms Array101.OrderCut.Partition.Legal.split_cap

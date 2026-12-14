import PalmPair101
/- Integer prices isolate only the five marginals in PalmOrder.rigid. -/
namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1000000
variable {V H:Type} {s l r:List H} {z:H→V→Prop} {a b c d:List V}
  {R S:V→V→Prop} {x:V} {k m:Nat}

def price (m k a b c:Nat) := a*min (k*b) ((m-k)*c)
def coin (z:H→V→Prop) (b c:List V) (m k:Nat) (p:H) :=
  min (k*count b (z p)) ((m-k)*count c (z p))
def purse (z:H→V→Prop) (s:List H) (b c:List V) (m k:Nat) (x:V) :=
  total s fun p=>yes (z p x)*coin z b c m k p

def spent (z:H→V→Prop) (s:List H) (a b c:List V) (m k:Nat) :=
  total s fun p=>price m k (count a (z p)) (count b (z p)) (count c (z p))
theorem purse_sum (z:H→V→Prop) (s:List H) (a b c:List V) (m k:Nat) :
    total a (purse z s b c m k)=spent z s a b c m k := by
  unfold purse
  rw [total_flip a s (fun x p=>yes (z p x)*coin z b c m k p)]
  unfold spent
  simp only [right]
  apply eq_total
  intro p _
  unfold price
  rw [count_total];rfl
theorem purse_left : purse z s b c m k x ≤ k * seen z s x b := by
  unfold seen purse
  rw [←total_const]
  apply total_mono
  intro p _
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.min_le_left ..)
theorem purse_right : purse z s b c m k x ≤ (m-k) * seen z s x c := by
  unfold seen purse
  rw [←total_const]
  apply total_mono
  intro p _
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)

theorem wallet (u:Simple s z a b) (v:Simple s z a c) (n:s.Nodup) (m k:Nat) :
    spent z s a b c m k ≤ price m k a.length b.length c.length := by
  rw [←purse_sum]
  apply total_le
  intro i hi
  exact Nat.le_min.mpr ⟨(Nat.le_trans purse_left (Nat.mul_le_mul_left _ (u.cap n hi))),
    (Nat.le_trans purse_right (Nat.mul_le_mul_left _ (v.cap n hi)))⟩

theorem margin (h:Side z s l R a b) (g:Side z s l S a c)
    (u:Simple s z a b) (v:Simple s z a c) (n:s.Nodup) (e:s=l++r)
    (m k:Nat) (i:x∈a) :
    k*count b (R x) ≤ (m-k)*count c (S x) + (k*b.length-purse z s b c m k x) := by
  have base := Nat.mul_le_mul_left k (h.right_le u n e i)
  have right := Nat.le_trans (purse_right (b:=b) (m:=m) (k:=k))
    (Nat.mul_le_mul_left _ (g.left v n (by subst s;exact List.sublist_append_left ..) i))
  have left : purse z r b c m k x≤k*seen z r x b:=purse_left
  have split:purse z s b c m k x=purse z l b c m k x+purse z r b c m k x:=by
    simp [e,purse,total]
  have split':seen z s x b=seen z l x b+seen z r x b:=by simp [e,seen,total]
  rw [split',Nat.mul_add,Nat.mul_add,Nat.mul_add] at base
  omega

theorem exchange {B C b c e:Nat} (p:b≤B) (q:c≤C)
    (_u:(B+C)*k≤m*C) (v:m*C≤(B+C)*k+(B+C))
    (km:k≤m) (h:k*b≤(m-k)*c+e) :
    m*(C*b)≤m*(B*c)+(B+C)*(e+(B+C)) := by
  have h₁:=Nat.mul_le_mul_right b v
  have h₂:=Nat.mul_le_mul_right c v
  have h₃:=Nat.mul_le_mul_left (B+C) h
  have h₄:=Nat.mul_le_mul_left (B+C) (Nat.add_le_add p q)
  have h₅:(B+C)*(m-k)*c+(B+C)*k*c=(B+C)*m*c := by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel km]
  grind

theorem select_rate (m b c:Nat) : ∃k:Nat,k≤m ∧ (b+c)*k≤m*c ∧ m*c≤(b+c)*k+(b+c) := by
  by_cases h:b+c=0
  · exact ⟨0,by omega,by simp,by rw [show c=0 by omega];simp⟩
  have pos:0<b+c:=by omega
  let k:=m*c/(b+c)
  have u:(b+c)*k≤m*c:=Nat.mul_div_le .. 
  have bnd:=Nat.mul_le_mul_left m (show c≤b+c by omega)
  have wd:=Nat.mod_add_div (m*c) (b+c)
  have md:=Nat.mod_lt (m*c) pos
  refine ⟨k,Nat.le_of_mul_le_mul_left ?_ pos,u,?_⟩
  · exact Nat.le_trans (Nat.le_trans u bnd) (Nat.le_of_eq (Nat.mul_comm ..))
  unfold k;omega

theorem discrepancy (h:Side z s l R a b) (g:Side z s l S a c)
    (u:Simple s z a b) (v:Simple s z a c) (n:s.Nodup) (e:s=l++r)
    (m J L:Nat) (pm:0<m) (bc:b.length+c.length≤L)
    (hf:∀k≤m,price m k a.length b.length c.length ≤ spent z s a b c m k+J) :
    test a b c R S ((L*(J+a.length*L))/m+1) := by
  let B:=b.length
  let C:=c.length
  obtain ⟨k,km,p,q⟩:=select_rate m B C
  let toll:=fun i=>k*B-purse z s b c m k i
  have ef:total a toll≤J := by
    have f:=hf _ km
    have eq:price m k a.length b.length c.length=a.length*(k*B):=by
      unfold price
      rw [Nat.min_eq_left (show k*b.length≤(m-k)*c.length from ?_)]
      change k*B≤(m-k)*C
      have eq:(m-k)*C+k*C=m*C:=by rw [←Nat.add_mul,Nat.sub_add_cancel km]
      grind
    have ttl:total a toll + spent z s a b c m k=a.length*(k*B):=by
      rw [←purse_sum,← total_plus,← total_flat]
      apply eq_total
      intro i hi
      exact Nat.sub_add_cancel (Nat.le_trans purse_left (Nat.mul_le_mul_left _ (u.cap n hi)))
    omega
  intro w M bound
  let E:=L*(J+a.length*L)
  have tr (i) (j:i∈a) :
      m*(C*(w i*count b (R i))) ≤
      m*(B*(w i*count c (S i)))+M*(L*(toll i+L)) := by
    have c₁:count b (R i)≤B:=List.length_filter_le ..
    have c₂:count c (S i)≤C:=List.length_filter_le ..
    have ex:=exchange c₁ c₂ p q km (margin h g u v n e m k j)
    have sm:=Nat.mul_le_mul_left (w i) ex
    have e':(w i)*((B+C)*(toll i+(B+C)))≤M*(L*(toll i+L)):=
      Nat.mul_le_mul (bound _ j) (Nat.mul_le_mul bc (Nat.add_le_add_left bc _))
    unfold toll at *
    grind
  have ht:=total_mono a tr
  simp only [total_plus,total_const,total_flat] at ht
  have waste : M*(L*(total a toll+a.length*L)) ≤ M*E :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right ef _))
  have over: E≤m*(E/m+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have:=Nat.mod_lt E pm
    have:=Nat.mod_add_div E m
    omega
  apply Nat.le_of_mul_le_mul_left _ pm
  rw [Nat.mul_add,Nat.mul_left_comm m M]
  exact Nat.le_trans ht (Nat.add_le_add_left
    (Nat.le_trans waste (Nat.mul_le_mul_left M over)) _)

end
end Array101.OrderCut
#print axioms Array101.OrderCut.discrepancy

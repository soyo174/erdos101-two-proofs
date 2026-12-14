import PalmBoard101
/- Reconstructed counting ledger; no regularity or distinctness beyond the four pair conditions. -/
namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000
variable {V H E:Type} {s l r:List H} {z:H→V→Prop} {a b c d:List V}
  {R S:V→V→Prop} {x:V}

theorem only_one (n:s.Nodup) {P:H→Prop}
    (h:∀p∈s,∀q∈s,P p→P q→p=q) : count s P≤1 := by
  let t:=select s P
  by_cases k:t=[]
  · change t.length≤1;simp [k]
  obtain ⟨p,m⟩:=List.exists_mem_of_ne_nil _ k
  have u:=picked.mp m
  have d:t.Nodup:=n.sublist List.filter_sublist
  exact d.length_le_of_subset (l₂:=[p]) (fun _ e=>List.mem_singleton.mpr
    (h _ (picked.mp e).1 _ u.1 (picked.mp e).2 u.2))

theorem booked_le (n:s.Nodup) (t:List E) (w:E→H) (p:H→Prop) :
    total s (fun u=>if p u then (block t w u).length else 0) ≤
    (select t (fun e=>p (w e))).length := by
  let f:=select t (fun e=>p (w e))
  have h : total s (fun u=>if p u then (block t w u).length else 0) ≤
      total s (fun u=>count f (fun e=>w e=u)) := by
    refine total_mono _ fun u _=>?_
    split
    · rename_i pu
      have q:select f (fun e=>w e=u)=block t w u := by
        unfold f select block
        simp only [select,List.filter_filter]
        apply congrArg (fun k=>List.filter k t)
        funext e
        by_cases a:w e=u <;> simp [a,pu]
      change _ ≤ (select f _).length
      rw [q];exact Nat.le_refl _
    exact Nat.zero_le _
  refine Nat.le_trans h ?_
  simp only [count_total]
  rw [total_flip s f (fun u e=>yes (w e=u))]
  refine Nat.le_trans (total_le _ _ 1 ?_) (by simp [f])
  intro i _
  rw [← count_total]
  exact only_one n fun _ _ _ _ x y=>x.symm.trans y

theorem Simple.turn (h:Simple s z a b) : Simple s z b a :=
  fun _ i _ j _ p _ q h₁ h₂ h₃ h₄=>h _ j _ i _ p _ q h₂ h₁ h₄ h₃

theorem Side.turn (h:Side z s l R a b) : Side z s l (flip R) b a :=
  fun _ i _ j _ p h₁ h₂=>h _ j _ i _ p h₂ h₁

def seen (z:H→V→Prop) (s:List H) (x:V) (b:List V) :=
  total s (fun p=>yes (z p x)*count b (z p))
def rent (z:H→V→Prop) (a b:List V) (p:H) :=
  count a (z p)*count b (z p)
theorem seen_eq (z:H→V→Prop) (s:List H) (x:V) (b:List V) :
    seen z s x b=total b (fun j=>count s (fun p=>z p x ∧ z p j)) := by
  unfold seen
  simp only [count_total]
  rw [total_flip b s (fun j p=>yes (z p x ∧ z p j))]
  apply eq_total
  intro p _
  rw [←total_const]
  apply eq_total
  intro j _
  unfold yes;grind

theorem sum_seen (z:H→V→Prop) (s:List H) (a b:List V) :
    total a (fun x=>seen z s x b)=total s (rent z a b) := by
  unfold seen
  rw [total_flip a s (fun x p=>yes (z p x)*count b (z p))]
  simp only [right]
  exact eq_total fun p _=>congrArg (fun k=>k*count b (z p)) (count_total a (z p)).symm

theorem Simple.allow (h:Simple s z a b) (n:s.Nodup) (i:x∈a)
    (P:V→Prop) (q:∀j∈b,∀p∈s,z p x→z p j→P j) :
    seen z s x b ≤ count b P := by
  rw [seen_eq,count_total b P]
  apply total_mono
  intro j hj
  let F:=fun p=>z p x ∧ z p j
  by_cases y:P j
  · rw [yes,if_pos y]
    exact only_one n fun p hp r hr g u=>h _ i _ hj _ hp _ hr g.1 g.2 u.1 u.2
  have l:count s F=0:=by
    rw [count_total]
    have w:total s (fun p=>yes (F p))≤s.length*0:=by
      refine total_le _ _ _ fun p hp=>?_
      have u:¬F p:=fun v=>y (q _ hj p hp v.1 v.2)
      simp [yes,u]
    omega
  change count s F≤_
  rw [l];omega

theorem Simple.cap (h:Simple s z a b) (n:s.Nodup) (i:x∈a) : seen z s x b ≤ b.length :=
  Nat.le_trans (h.allow n i (fun _=>True) (fun _ _ _ _ _ _=>trivial)) (List.length_filter_le ..)
theorem Simple.fund (h:Simple s z a b) (n:s.Nodup) :
    total s (rent z a b)≤a.length*b.length := by
  rw [←sum_seen];exact total_le _ _ _ fun _ i=>h.cap n i

theorem Side.left (h:Side z s l R a b) (p:Simple s z a b) (n:s.Nodup)
    (u:l.Sublist s) (i:x∈a) : seen z l x b ≤ count b (R x) :=
  Simple.allow (s:=l) (z:=z) (a:=a)
    (fun _ i _ j _ y _ w=>p _ i _ j _ (u.subset y) _ (u.subset w)) (n.sublist u) i _
    fun _ j _ y v w=>(h _ i _ j _ (u.subset y) v w).mpr y

theorem Side.right_le (h:Side z s l R a b) (p:Simple s z a b) (n:s.Nodup)
    (e:s=l++r) (i:x∈a) : count b (R x)+seen z s x b ≤ b.length+seen z l x b := by
  subst s
  have u:r.Sublist (l++r):=List.sublist_append_right ..
  have H:seen z r x b ≤ count b (fun j=>¬R x j) :=
    Simple.allow (s:=r) (z:=z) (a:=a)
      (fun _ i _ j _ y _ w=>p _ i _ j _ (u.subset y) _ (u.subset w)) (n.sublist u) i _
      fun _ j _ y v w k=>(List.nodup_append.mp n).2.2 _ ((h _ i _ j _ (u.subset y) v w).mp k) _ y rfl
  have h₁:seen z (l++r) x b = seen z l x b+seen z r x b:=by simp [seen,total]
  have h₂:count b (R x) ≤ b.length:=List.length_filter_le ..
  rw [opposite] at H
  omega

end
end Array101.OrderCut
#print axioms Array101.OrderCut.Simple.fund

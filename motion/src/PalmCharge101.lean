import PalmScale101
namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000

private theorem square_corner {a b d m T D:Nat} (pm:0<m) (bd:m≤b*d) (ab:a*b≤T)
    (ad:a*d≤T) (den:T≤D*m) : a*a≤D*T := by
  apply Nat.le_of_mul_le_mul_left _ pm
  have w:=Nat.mul_le_mul (Nat.le_trans ab den) ad
  have h:=Nat.mul_le_mul_right (a*a) bd
  grind

theorem square_roles {a b c d m D:Nat} (pm:0<m) (ac:m≤a*c)
    (bd:m≤b*d) (den:ledger a b c d≤D*m) :
    (a+b+c+d)^2≤(4*D+2)*ledger a b c d := by
  have A:=square_corner (a:=a) pm bd (by unfold ledger;omega) (by unfold ledger;omega) den
  have B:=square_corner (a:=b) pm ac (by rw [Nat.mul_comm];unfold ledger;omega)
    (by unfold ledger;omega) den
  have C:=square_corner (a:=c) pm bd (by rw [Nat.mul_comm];unfold ledger;omega)
    (by unfold ledger;omega) den
  have D':=square_corner (a:=d) pm ac (by rw [Nat.mul_comm];unfold ledger;omega)
    (by rw [Nat.mul_comm];unfold ledger;omega) den
  unfold ledger at *
  grind

def tax (m a b c:Nat):=total (List.range (m+1)) (fun k=>price m k a b c)
def unit (m:Nat):=5*((m+1)*(m+1))
def cost (m a b c d:Nat) := unit m*ledger a b c d+
  tax m a b d+tax m d c a+tax m d a b+tax m b d a+tax m c a d

theorem tax_le (m a b c:Nat) : tax m a b c≤((m+1)*(m+1))*(a*b):=by
  have h:tax m a b c ≤ (List.range (m+1)).length*(a*((m+1)*b)):=by
    refine total_le _ _ _ fun k hk=>Nat.mul_le_mul_left a
      (Nat.le_trans (Nat.min_le_left ..) (Nat.mul_le_mul_right _ ?_))
    exact Nat.le_of_lt (List.mem_range.mp hk)
  rw [List.length_range] at h
  grind

theorem cost_bound (m a b c d:Nat) :
    unit m*ledger a b c d≤cost m a b c d ∧
    cost m a b c d≤2*unit m*ledger a b c d := by
  let t:=ledger a b c d
  let K:=(m+1)*(m+1)
  have step {x y z:Nat} (p:x*y≤t): tax m x y z≤K*t:=
    Nat.le_trans (tax_le ..) (Nat.mul_le_mul_left _ p)
  have A:tax m a b d≤K*t:=step (by unfold t ledger;omega)
  have B:tax m d c a≤K*t:=step (by rw [Nat.mul_comm];unfold t ledger;omega)
  have C:tax m d a b≤K*t:=step (by rw [Nat.mul_comm];unfold t ledger;omega)
  have D:tax m b d a≤K*t:=step (by unfold t ledger;omega)
  have E:tax m c a d≤K*t:=step (by rw [Nat.mul_comm];unfold t ledger;omega)
  change 5*K*t≤_ ∧ _≤2*(5*K)*t
  change 5*K*t≤5*K*t+_+_+_+_+_ ∧ 5*K*t+_+_+_+_+_≤_
  grind

theorem cost_mono (m:Nat) {a b c d e f g h:Nat}
    (ha:e≤a) (hb:f≤b) (hc:g≤c) (hd:h≤d) :
    cost m e f g h +unit m*ledger a b c d ≤ cost m a b c d+unit m*ledger e f g h := by
  have step {x y z u v w:Nat} (l:x≤u) (r:y≤v) (p:z≤w):tax m x y z≤tax m u v w:=by
    apply total_mono
    intro k _
    exact Nat.mul_le_mul l (Nat.le_min.mpr
      ⟨Nat.le_trans (Nat.min_le_left ..) (Nat.mul_le_mul_left _ r),
        Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_left _ p)⟩)
  have:=step ha hb hd;have:=step hd hc ha;have:=step hd ha hb
  have:=step hb hd ha;have:=step hc ha hd
  unfold cost;omega

variable {V H:Type} {s l r:List H} {z:H→V→Prop} {a b c d:List V}
  {R S:V→V→Prop} {x:V} {k m:Nat}

def levy (z:H→V→Prop) (s:List H) (a b c:List V) (m:Nat) :=
  total s fun p=>tax m (count a (z p)) (count b (z p)) (count c (z p))

theorem debt_le {s:List H} {F G:H→Nat} (pay:∀p∈s,F p≤G p)
    {p:H} (i:p∈s) : G p + total s F≤F p + total s G := by
  have step:=part (F:=fun p=>G p-F p) i
  have add : total s (fun p=>G p-F p)+total s F = total s G:=by
    rw [←total_plus]
    exact eq_total fun _ h=>Nat.sub_add_cancel (pay _ h)
  have:=pay _ i
  omega

theorem bill (u:Simple s z a b) (v:Simple s z a c) (n:s.Nodup) (m:Nat) :
    levy z s a b c m ≤ tax m a.length b.length c.length ∧
      ∀k≤m,price m k a.length b.length c.length +levy z s a b c m ≤
        spent z s a b c m k+tax m a.length b.length c.length := by
  have e:levy z s a b c m=total (List.range (m+1)) (spent z s a b c m) :=
    total_flip s _ (fun p k=>price m k (count a (z p)) (count b (z p)) (count c (z p)))
  rw [e]
  have le (k) (_:k∈List.range (m+1)):=wallet u v n m k
  exact ⟨total_mono _ le,fun k l=>debt_le le (List.mem_range.mpr (by omega: k<m+1))⟩

end
end Array101.OrderCut
#print axioms Array101.OrderCut.bill

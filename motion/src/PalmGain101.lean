import PalmCut101
namespace Array101.OrderCut.Partition
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1300000

variable {V H:Type} {s:List H} {p:Partition V H} {P:Family} {N D m:Nat}

private theorem loss_one {a b c d e f g h:Nat} (ha:e≤a) (hb:f≤b) (hc:g≤c) (hd:h≤d) :
    (a-e)*g ≤ ledger a b c d - ledger e f g h ∧
    (b-f)*h ≤ ledger a b c d - ledger e f g h ∧
    (c-g)*e ≤ ledger a b c d - ledger e f g h ∧
    (d-h)*f ≤ ledger a b c d - ledger e f g h := by
  have:=Nat.mul_le_mul ha hb;have:=Nat.mul_le_mul ha hd
  have:=Nat.mul_le_mul hb hc;have:=Nat.mul_le_mul hc hd
  have:=Nat.mul_le_mul ha hc;have:=Nat.mul_le_mul hb hd
  have:=Nat.mul_le_mul_left a hc;have:=Nat.mul_le_mul_left b hd
  have:=Nat.mul_le_mul_right c ha;have:=Nat.mul_le_mul_right d hb
  simp only [ledger,Nat.sub_mul,Nat.mul_comm c e,Nat.mul_comm g e,
    Nat.mul_comm d f,Nat.mul_comm h f];omega

private theorem loss_bound {a b c d e f g h n T:Nat}
    (ha:e≤a) (hb:f≤b) (hc:g≤c) (hd:h≤d)
    (ac:n≤e*g) (bd:n≤f*h)
    (r:T=ledger a b c d-ledger e f g h) :
    n*((a-e)+(b-f)+(c-g)+(d-h))≤4*(a+b+c+d)*T := by
  obtain ⟨p,q,u,v⟩:=loss_one ha hb hc hd
  rw [←r] at p q u v
  have a₀:=Nat.mul_le_mul_right (a-e) ac
  have b₀:=Nat.mul_le_mul_right (b-f) bd
  have c₀:=Nat.mul_le_mul_right (c-g) ac
  have d₀:=Nat.mul_le_mul_right (d-h) bd
  have:=Nat.mul_le_mul ha p;have:=Nat.mul_le_mul hb q
  have:=Nat.mul_le_mul hc u;have:=Nat.mul_le_mul hd v
  grind

private theorem width_from_loss {n S L T:Nat} (pp:0<N) (sn:n<N)
    (sz:S*S≤boxFee D*N) (neg:N-n≤L*L) (gi:gate D*(N-n)<N) (le:n*L≤4*S*T) :
    2*D*(N-n)≤T := by
  have sub:N-n+n=N:=Nat.sub_add_cancel (Nat.le_of_lt sn)
  have half:N≤2*n:=by
    unfold gate at gi
    rw [Nat.add_mul] at gi
    omega
  apply Nat.le_of_not_lt
  intro h
  let k:=N-n
  have kp:0<k:=by unfold k;omega
  have bound:N*L≤16*S*D*k:=by
    have:=Nat.mul_le_mul_right L half
    have:=Nat.mul_le_mul_left (4*S) (Nat.le_of_lt h)
    change T<2*D*k at h
    unfold k
    grind
  have low:=Nat.mul_le_mul_left (N*N) neg
  have pay:=Nat.mul_le_mul bound bound
  have due:=Nat.mul_le_mul_left (256*D*D*k*k) sz
  have expr:256*D*D*boxFee D*k<N:=by
    unfold gate at gi
    rw [Nat.add_mul] at gi
    unfold k;omega
  have tol:=Nat.mul_lt_mul_of_pos_right expr (Nat.mul_pos pp kp)
  change N*N*k≤_ at low
  grind

theorem Legal.gain (h:p.Legal P N) (f:p.CoversMass) (pp:0<N)
    (den:p.value≤D*N) {i:H} (ii:i∈p.s) (gi:gate D*(N-p.w i)<N) :
    2*D*(N-p.w i) ≤ p.value-p.piece i := by
  let L:=(p.a.length-count p.a (p.z i))+(p.b.length-count p.b (p.z i))+
    (p.c.length-count p.c (p.z i))+(p.d.length-count p.d (p.z i))
  have w:p.width*p.width≤boxFee D*N:=by
    rw [←Nat.pow_two]
    refine Nat.le_trans (square_roles pp h.ac h.bd den) ?_
    rw [boxFee,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ den
  have neg:N-p.w i≤L*L:=by
    refine Nat.le_trans (h.spent _ ii) ?_
    unfold L ledger
    grind
  refine width_from_loss pp (h.shrink _ ii) w neg gi ?_
  exact loss_bound (List.length_filter_le ..) (List.length_filter_le ..)
    (List.length_filter_le ..) (List.length_filter_le ..) (f.ac _ ii) (f.bd _ ii) rfl

theorem Legal.drop (h:p.Legal P N) (f:p.CoversMass) (pp:0<N)
    (den:p.value≤D*N) {i:H} (ii:i∈p.s) (gi:gate D*(N-p.w i)<N) (m:Nat)
    (pr:p.due m≤unit m*D*N) :
    p.owed m i*(N*N)≤p.due m*(p.w i*p.w i) := by
  have h₁:=h.gain f pp den ii gi
  have h₂: p.owed m i+unit m*p.value≤p.due m+unit m*p.piece i :=
    cost_mono m (List.length_filter_le ..) (List.length_filter_le ..)
      (List.length_filter_le ..) (List.length_filter_le ..)
  have le:p.piece i ≤p.value:=Nat.le_trans (part ii) h.balance
  have d : p.owed m i+unit m*(2*D*(N-p.w i))≤p.due m:=by
    have z:=Nat.mul_le_mul_left (unit m) h₁
    rw [Nat.mul_sub (unit m)] at z
    have:=Nat.mul_le_mul_left (unit m) le
    omega
  have ud:=(h.shrink _ ii)
  have r:=Nat.mul_le_mul_right (N*N) d
  have l:=Nat.mul_le_mul_right (2*(N-p.w i)*N) pr
  have v:p.w i*p.w i+2*(N-p.w i)*N≥N*N:=by
    have z:=Nat.sub_add_cancel (Nat.le_of_lt ud)
    have g:(N-p.w i)*(N-p.w i)+2*(N-p.w i)*p.w i+p.w i*p.w i=N*N:=by grind
    have q:=(congrArg (fun w=>(N-p.w i)*w) z)
    grind
  have:=Nat.mul_le_mul_left (p.due m) v
  grind

end
end Array101.OrderCut.Partition
#print axioms Array101.OrderCut.Partition.Legal.drop

import RillFrame101
namespace Array101.Rill
open Array101.Rail
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]
variable {z:K×K}

theorem bounded (dt:t.Nodup) (ha:known s t a) (hb:known s t b)
    (A:trace t a x y w) (ab:Clear t a b)
    (i:l.Sublist t) {Q:K×K→Nat} (eq:Q z=cap s t b x y w z)
    (h:∀e∈l,w e=z→2*k^3*cost s x y (sky x y (a e))≤Q z) :
    (block l w z).length ≤ drain (bank s (sky x y)) k (cost s x y) Q z := by
  let L:=fun e=>sky x y (a e)
  have pay:=OrderCut.complete (z:=L) (s:=bank s (sky x y)) (block l w z)
    (fun e g=>bank_in.mpr ⟨_,ha _ (i.subset (select_in g).1),rfl⟩)
  refine Nat.le_trans pay (total_mono _ ?_)
  intro v _
  by_cases d:block (block l w z) L v=[]
  · rw [d];exact Nat.zero_le _
  obtain ⟨e,p⟩:=List.exists_mem_of_ne_nil _ d
  obtain ⟨q,r⟩:=select_in p
  obtain ⟨m,n⟩:=select_in q
  have r:L e=v:=r
  have yv:passes z v:=by rw [←n,←r]; exact A _ (i.subset m)
  have pv:2*k^3*cost s x y v≤Q z:=by rw [←r]; exact h _ m n
  unfold meter
  rw [if_pos ⟨yv,pv⟩,eq]
  unfold cap cost
  rw [←box_length]
  refine Abel.charge (f:=fun e=>(b e,a e)) (dt.sublist ((sub.trans sub).trans i)) ?_ ?_
  · intro f g
    obtain ⟨h,k⟩:=select_in g
    obtain ⟨p,d⟩:=select_in h
    exact mem_box.mpr ⟨staff_in hb (i.subset p) d,selected.mpr ⟨ha _ (i.subset p),k⟩⟩
  intro f g j z u
  exact ab _ (i.subset (select_in (select_in g).1).1)
    _ (i.subset (select_in (select_in z).1).1) (congrArg Prod.snd u) (congrArg Prod.fst u)

def clip (s:List V) (t:List E) (b c:E→V) (x y:V→K) (w:E→K×K) (k:Nat) (p:K×K) :=
  let q:=min (cap s t b x y w p) (cap s t c x y w p)
  if 52*k^3*q≤s.length then q else 0

def price (k:Nat) := k*(52*k^3)^2

def near (s:List V) (t:List E) (a b:E→V) (x y:V→K) (w:E→K×K) (k:Nat) (e:E) :=
  cap s t b x y w (w e) ≤ (k*(2*k^3))*cost s x y (sky x y (a e))

theorem receipts (kp:0<k) (r:Ready s t a b c) (A:trace t a x y w)
    (sz:∀p,price k*(block t w p).length≤s.length^2)
    (i:l.Sublist t) (u:∀e∈l,¬near s t a b x y w k e) (p:K×K) :
    k*(block l w p).length ≤
      cap s t a x y w p*cap s t b x y w p+
      cap s t b x y w p*cap s t c x y w p+
      k*drain (bank s (sky x y)) k (cost s x y) (clip s t b c x y w k) p := by
  let B:=cap s t b x y w p
  let C:=cap s t c x y w p
  let Q:=min B C
  have fit:(block l w p).length≤(block t w p).length:=by
    apply (r.nd.sublist (sub.trans i)).length_le_of_subset
    intro e g
    exact selected.mpr ⟨i.subset (select_in g).1,(select_in g).2⟩
  by_cases d:B≤k*Q
  · by_cases ok:52*k^3*Q≤s.length
    · have eq:clip s t b c x y w k p=Q:=if_pos ok
      have g (e) (v:e∈l) (z:w e=p):2*k^3*cost s x y (sky x y (a e))≤clip s t b c x y w k p:=by
        have h:=u _ v
        unfold near at h
        rw [z,Nat.mul_assoc] at h
        rw [eq]
        apply Nat.le_of_mul_le_mul_left _ kp
        exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) d
      refine Nat.le_trans (Nat.mul_le_mul_left k ?_) (Nat.le_add_left _ _)
      rcases Nat.le_total B C with e|e
      · exact bounded r.nd r.ka r.kb A r.ab i (eq.trans (Nat.min_eq_left e)) g
      exact bounded r.nd r.ka r.kc A r.ac i (eq.trans (Nat.min_eq_right e)) g
    have v:=Nat.le_trans (Nat.mul_le_mul_left _ fit) (sz p)
    have b:=Nat.pow_le_pow_left (Nat.le_of_not_ge ok) 2
    have q:Q^2≤B*C:=by rw [Nat.pow_two];exact Nat.mul_le_mul (Nat.min_le_left ..) (Nat.min_le_right ..)
    have paid:(52*k^3)^2*(k*(block l w p).length)≤(52*k^3)^2*(B*C):=by
      rw [show (52*k^3)^2*(k*(block l w p).length)=price k*(block l w p).length by unfold price;grind]
      rw [Nat.mul_pow] at b
      exact Nat.le_trans v (Nat.le_trans b (Nat.mul_le_mul_left _ q))
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left paid (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos kp))))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have q:C=Q:=by
    by_cases b:B≤C
    · have z:=Nat.le_mul_of_pos_left B kp
      rw [show Q=B from Nat.min_eq_left b] at d
      omega
    exact (Nat.min_eq_right (Nat.le_of_not_ge b)).symm
  have q':k*C≤B:=by rw [q]; omega
  have v:=Nat.mul_le_mul_left k (Nat.le_trans fit (cover (x:=x) (y:=y) r.nd r.ka r.kc r.ac))
  rw [Nat.mul_left_comm] at v
  exact Nat.le_trans (Nat.le_trans v (Nat.mul_le_mul_left _ q'))
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

end
end Array101.Rill
#print axioms Array101.Rill.receipts

import RillRisk101
namespace Array101.Rill
open Array101.Rail Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S P F L:List (K×K)} {p q z:K×K} {b n d H M k m w r R A B:Nat}
  {W Q:K×K→Nat}
variable {E: Type} {t l:List E} {a b c w:E→K×K} {T:List K} {u v:K} {i j e:E}

def behind (u:K) (p q:K×K):= ht q u<ht p u ∨ ht q u=ht p u ∧ q.1<p.1

def rank (S:List (K×K)) (u:K) (p:K×K):=count S (behind u p)

def below (z p:K×K):=ht p z.1<z.2

def order (S:List (K×K)) (z:K×K):=count S (below z)

theorem rank_lt (h:p∈S) (l:behind u q p):rank S u p<rank S u q:=by
  have pos:0<count S (fun w=>w=p):=List.length_pos_of_mem (selected.mpr ⟨h,rfl⟩)
  have low:rank S u p+count S (fun w=>w=p)≤rank S u q:=by
    unfold rank
    rw [count_total,count_total,count_total,←total_plus]
    refine total_mono _ ?_
    intro i _
    unfold yes
    unfold behind at *
    split <;> split <;> split <;> grind
  omega

theorem rank_eq (h:p∈S) (l:q∈S) (e:rank S u p=rank S u q):p=q:=by
  have a:¬behind u p q:=fun m=>Nat.ne_of_lt (rank_lt l m) e.symm
  have b:¬behind u q p:=fun m=>Nat.ne_of_lt (rank_lt h m) e
  unfold behind ht at *
  have x:p.1=q.1:=by grind
  rw [x] at a b
  exact Prod.ext x (by grind)

theorem balanced (g:zone T k z.1=zone T k u) (h:passes z p):
    rank S u p≤order S z+count S (risk T k z.1 p) ∧
    order S z≤rank S u p+count S (risk T k z.1 p):=by
  have cmp (q:K×K) (r:¬risk T k z.1 p q): behind u p q ↔ below z q:=by
    unfold passes at h
    unfold below behind
    constructor
    · intro j
      exact byContradiction fun n=>r (alerts (by grind) (by grind) (by grind) g)
    intro m
    have q':ht p u>ht q u:=by
      exact byContradiction fun n=>r ⟨by grind,(alerts (by grind:p≠q) (by grind:ht p u≤ht q u) (by grind:ht q z.1≤ht p z.1) g.symm).2.trans g.symm⟩
    exact .inl q'
  unfold rank order
  rw [count_total,count_total,count_total,←total_plus,←total_plus]
  constructor <;> refine total_mono _ ?_ <;> intro i _ <;>
    have z:=cmp i <;> unfold yes <;> split <;> split <;> split <;> grind

def tile (T:List K) (S:List (K×K)) (k:Nat) (z:K×K):=
  (zone T k z.1,order S z/k)

def guard (d:Nat) := 12*d+2

theorem close_ranks (hz:zone T k z.1=zone T k u)
    (lo:danger S T k w a e≤6*d*k) (h:passes (w e) (a e))
    (same:tile T S k (w e)=tile T S k z) (kp:0<k):
    rank S u (a e) ≤ k*(order S z/k)+(6*d+1)*k ∧
    k*(order S z/k)≤rank S u (a e) + 6*d*k := by
  have j:zone T k (w e).1=zone T k u:=(congrArg Prod.fst same).trans hz
  have q:=balanced (S:=S) j h
  have r:=Nat.mod_lt (order S (w e)) kp
  have t:=Nat.mod_add_div (order S (w e)) k
  rw [show order S (w e)/k=order S z/k from congrArg Prod.snd same] at t
  rw [Nat.add_mul,Nat.one_mul]
  unfold danger at lo
  omega

def narrow (S:List (K×K)) (k d:Nat) (z:K×K) :=
  select S (fun p=>rank S z.1 p ≤ k*(order S z/k)+(6*d+1)*k ∧
    k*(order S z/k)≤rank S z.1 p + 6*d*k)

theorem narrow_size (kp:0<k) (ns:S.Nodup) (d:Nat) (z:K×K) :
    (narrow S k d z).length≤guard d*k:=by
  have m:guard d*k=6*d*k+6*d*k+2*k:=by unfold guard;grind
  have q:0<guard d*k:=by omega
  refine Nat.le_trans ?_ (show (List.range (guard d*k)).length≤guard d*k by simp)
  refine Abel.charge (f:=fun p=>rank S z.1 p%(guard d*k)) (ns.sublist List.filter_sublist)
    (fun _ _=>List.mem_range.mpr (Nat.mod_lt _ q)) ?_
  intro p h r i y
  obtain ⟨hi,H,h'⟩:=select_in h
  obtain ⟨ji,J,j'⟩:=select_in i
  rw [Nat.add_mul,Nat.one_mul] at H J
  exact rank_eq hi ji (Hol.Local.congruent (by omega) (by omega) y)

end
end Array101.Rill
#print axioms Array101.Rill.close_ranks
#print axioms Array101.Rill.narrow_size

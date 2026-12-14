import AffineRich101
import PalmGrid101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}

def known (s : List V) (t : List E) (a : E → V) := ∀e∈t,a e∈s
def fiber (s : List V) (u : V → K) (i : V) := (block s u (u i)).length

theorem prepaid {x : List H} (nd : x.Nodup) (t : List E) (w : E → H) :
    total x (fun p => (block t w p).length) ≤ t.length := by
  have h := booked_le nd t w (fun _ => True)
  simp only [if_true] at h
  exact Nat.le_trans h List.filter_sublist.length_le

theorem bills (t : List E) (w : E → H) :
    total (bank t w) (fun p => (block t w p).length)= t.length :=
  Nat.le_antisymm (prepaid (OrderCut.nodup t w) t w) (OrderCut.complete t (fun _ h => owns h w))

/-- Overloaded bins carry no more than the label budget. -/
theorem toll {f : E → H} (k : Nat)
    (h : ∀p∈bank t f, k ≤ (block t f p).length) :
    (bank t f).length*k ≤ t.length := by
  exact Nat.le_trans (by rw [←total_flat]; exact total_mono _ h)
    (prepaid (OrderCut.nodup t f) t f)

theorem same {u : V → K} {a : E → V} (h : known s t a)
    {f : K} {e : E} (he : e∈block t (fun e => u (a e)) f) :
    a e∈block s u f :=
  picked.mpr ⟨h _ (select_in he).1,(select_in he).2⟩

theorem bound {f : E → H} (h : known s t a) (nd : t.Nodup)
    (small : ∀e∈t,fiber s u (a e) ≤ k)
    (uniq : ∀e∈t,∀g∈t, f e=f g → a e=a g → e=g)
    (shape : ∀e∈t,∀g∈t,f e=f g → u (a e)=u (a g)) (x : H) :
    (block t f x).length ≤ k := by
  by_cases z : block t f x=[]
  · simp [z]
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ z
  obtain ⟨inT,ex⟩ := select_in he
  refine Nat.le_trans (Abel.charge (f:=a) (nd.sublist sub) ?_ ?_) (small e inT)
  · intro g hg
    obtain ⟨p,q⟩ := select_in hg
    exact picked.mpr ⟨h _ p,shape _ p _ inT (q.trans ex.symm)⟩
  intro g hg l hl eq
  obtain ⟨p,q⟩ := select_in hg
  obtain ⟨r,s⟩ := select_in hl
  exact uniq g p l r (q.trans s.symm) eq

theorem simpleToll {f : E → H} (h : known s t a) (nd : t.Nodup)
    (small : ∀e∈t,fiber s u (a e) ≤ k)
    (uniq : ∀e∈t,∀g∈t, f e=f g → a e=a g → e=g)
    (shape : ∀e∈t,∀g∈t,f e=f g → u (a e)=u (a g)) :
    t.length ≤ (bank t f).length*k :=
  Nat.le_trans (OrderCut.complete _ (fun _ h => owns h f)) (total_le _ _ _
    (fun p _ => bound h nd small uniq shape p))

theorem bins {u : V → K} (lower : ∀e∈t, m≤k*fiber s u (a e)) :
    (bank t (fun e => u (a e))).length * m ≤ k*s.length := by
  let f := fun e => u (a e)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (prepaid (OrderCut.nodup t f) s u))
  rw [←total_flat,←total_const]
  refine total_mono _ fun p hp => ?_
  obtain ⟨e,he,rfl⟩ := bank_in.mp hp
  exact lower e he

end
end Array101.Band
#print axioms Array101.Band.simpleToll
#print axioms Array101.Band.bins
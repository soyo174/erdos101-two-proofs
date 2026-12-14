import ApertureHorizonBands101
/- Projectively bounded coefficient normalization; all constants are independent of the chart. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

def magnitude (z:K):= if 0≤z then z else -z

def Leading (k:Nat) (u:Nat→K) (j:Nat) :=
  j<k ∧ u j≠0 ∧ ∀i<k,magnitude (u i) ≤ magnitude (u j)

theorem headroom (v:∃i<k,u₀ i≠0) : ∃j:Nat,Leading k u₀ j:=by
  induction k with
  | zero=>obtain ⟨_,m,_⟩:=v;omega
  | succ k ih=>
    by_cases a:∃i<k,u₀ i≠0
    · obtain ⟨j,h,e,q⟩:=ih a
      by_cases z:magnitude (u₀ k)≤magnitude (u₀ j)
      · exact ⟨j,by omega,e,fun i hi=>by by_cases i=k <;> grind⟩
      have n:u₀ k≠0:=by unfold magnitude at z;split at z <;> split at z <;> grind
      exact ⟨k,by omega,n,fun i hi=>by by_cases i=k <;> grind⟩
    have zer (i:Nat) (e:i<k): u₀ i=0:=Classical.byContradiction fun r=>a ⟨i,e,r⟩
    have n:u₀ k≠0:=by obtain ⟨i,h,n⟩:=v;grind
    refine ⟨k,by omega,n,?_⟩
    intro i h
    by_cases g:i=k
    · rw [g];exact Std.le_refl _
    rw [zer i (by omega)];unfold magnitude;split <;> grind

theorem magnify {z a r:K} (n:a≠0) (g:Box (r*magnitude a) z):
    Box r (z/a):=by
  have p:=Field.div_mul_cancel (x:=z) n
  unfold Box at *
  unfold magnitude at g
  by_cases o:0<a
  · constructor <;> apply Variation.drop_right o <;> split at g <;> grind
  constructor <;> apply Variation.drop_right (show 0< -a by grind) <;> split at g <;> grind

theorem norm_row (p:Leading k u₀ j₀):
    Normed k (fun i=>u₀ i/u₀ j₀):=by
  refine ⟨?_,j₀,p.1,by simp only [Field.div_eq_mul_inv,Field.mul_inv_cancel p.2.1]⟩
  intro i h
  apply magnify p.2.1
  have v:=p.2.2 i h
  unfold magnitude at v ⊢
  unfold Box
  split at v <;> grind

def fitting (k:Nat) (ε:K) (u:Nat→K) (z:K):=
  ∃i<k,u i≠0 ∧ Box (ε*magnitude (u i)) (stripe k u z)

theorem leading_fit (p:Leading k u₀ j₀) (g:fitting k ε u₀ c) (e:0<ε):
    Box ε (stripe k (fun i=>u₀ i/u₀ j₀) c):=by
  have h:stripe k (fun i=>u₀ i/u₀ j₀) c=stripe k u₀ c/u₀ j₀:=by
    rw [show (fun i=>u₀ i/u₀ j₀)=(fun i=>(u₀ j₀)⁻¹*u₀ i) by
      funext;rw [Field.div_eq_mul_inv];grind, stripe_scale,Field.div_eq_mul_inv]
    grind
  rw [h]
  obtain ⟨i,m,_,s⟩:=g
  exact magnify p.2.1 (s.widen (OrderedRing.mul_le_mul_of_nonneg_left
    (p.2.2 i m) (Std.le_of_lt e)))

theorem merge {l:List Nat} {b:Nat→Quad V→Prop}
    (u:∀j∈l,Q*count t (b j)≤t.length) (r:∀e∈v,∃j∈l,b j e)
    (s:v.Sublist t) (p:t.Nodup):
    Q*v.length≤l.length*t.length:=by
  let f:=fun (l:List Nat) e=>∃j∈l,b j e
  have j(l:List Nat) (g:∀j∈l,Q*count t (b j)≤t.length) :
      Q*count t (f l)≤l.length*t.length:=by
    induction l with
    | nil=>rw [count,List.filter_eq_nil_iff.mpr (by simp [f])];simp
    | cons i l ih=>
      have k:=Radar.count_union (p:=f (i::l)) (q:=b i) (w:=f l) t (fun _ _=>by simp [f])
      rw [List.length_cons,Nat.add_mul l.length,Nat.one_mul,Nat.add_comm (l.length*t.length)]
      apply Nat.le_trans (Nat.mul_le_mul_left _ k)
      rw [Nat.mul_add]
      exact Nat.add_le_add (g i (by simp)) (ih fun _ x=>g _ (List.mem_cons_of_mem _ x))
  apply Nat.le_trans _ (j l u)
  apply Nat.mul_le_mul_left
  apply (p.sublist s).length_le_of_subset (l₂:=part t (f l))
  exact fun e i=>mem.mpr ⟨s.subset i,r e i⟩

theorem gather {P₀:Nat→Quad V→Prop} (p:0<t.length) (u:v.Sublist t) (n:t.Nodup) (r:∀e∈v,
    ∃j<k,P₀ j e) (h:∀j<k,(k+1)*Q*count t (P₀ j)≤t.length):
    Q*v.length<t.length:=by
  have m:=merge (l:=List.range k) (b:=P₀)
    (fun j z=>h j (List.mem_range.mp z))
    (fun e i=>by simpa using r e i) u n
  rw [List.length_range,Nat.mul_assoc] at m
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt m
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) p))

end
end Aperture101.Glint

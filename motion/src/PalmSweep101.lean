import PalmOrder101
import ApertureAffine101
/- Reconstructed from the adjacent exact Ports and Board proofs. -/
namespace Array101.OrderCut
open Lean.Grind Classical Aperture101 Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000
variable {V H : Type}

def ledger (a b c d : Nat) := a*b + a*c + a*d + b*c + b*d + c*d

structure Four (P:List V→List V→Prop) (a b c d:List V) : Prop where
  ab : P a b
  ac : P a c
  ad : P a d
  bc : P b c
  bd : P b d
  cd : P c d

def Simple (s:List H) (sees:H→V→Prop) (a b:List V) : Prop :=
  ∀i∈a,∀j∈b,∀p∈s,∀q∈s,sees p i→sees p j→sees q i→sees q j→p=q

def Before {K:Type} [LT K] (x:V→K) (a b:List V) := ∀i∈a,∀j∈b,x i<x j

def Tracks {K:Type} [Field K] (x y:V→K) (s:List (K×K)) (f:K×K→V→Prop) :=
  ∀p∈s,∀i,f p i→On x y p i

abbrev Family := Nat→Nat→Nat→Nat→Nat→Prop

theorem eq_total {s:List H} {F G:H→Nat} (h:∀p∈s,F p=G p) :
    total s F=total s G := Nat.le_antisymm
  (total_mono _ fun _ a=> Nat.le_of_eq (h _ a))
  (total_mono _ fun _ a=> Nat.le_of_eq (h _ a).symm)

theorem part {s:List H} {F:H→Nat} {p:H} (h:p∈s) : F p≤total s F := by
  induction s with
  | nil => cases h
  | cons a l ih =>
    have e : total (a::l) F=F a+total l F := by simp [total]
    rw [e]
    rcases List.mem_cons.mp h with h|h
    · subst a;omega
    have:=ih h;omega

end
end Array101.OrderCut

namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol Aperture101
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {V H K:Type} {a b c d:List V}

def Side (z:H→V→Prop) (s t:List H) (R:V→V→Prop) (a b:List V) :=
  ∀i∈a,∀j∈b,∀p∈s,z p i→z p j→(R i j ↔ p∈t)

def Sweeps (z:H→V→Prop) (s:List H) (a b c d:List V) :=
  ∀l r,s=l++r→∃R:V→V→Prop,Consistent R ∧ Four (Side z s l R) a b c d

def lexic {K:Type} [LE K] [LT K] (p q:K×K) := p.1<q.1 ∨ p.1=q.1 ∧ p.2≤q.2
def orderSites {K:Type} [LE K] [LT K] (s:List (K×K)) :=
  s.mergeSort (fun p q => decide (lexic p q))

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
theorem sorted (s:List (K×K)) : (orderSites s).Pairwise lexic := by
  suffices h:(orderSites s).Pairwise (fun p q=>decide (lexic p q)=true) by
    simpa only [decide_eq_true_eq] using h
  apply List.pairwise_mergeSort
  · simp only [lexic];grind
  simp only [Bool.or_eq_true,lexic];grind

theorem upper {s l r:List (K×K)} (n:s.Nodup) (o:s.Pairwise lexic) (e:s=l++r)
    (h:l≠[]) : ∃p:K×K,∀q∈s,(q∈l ↔ lexic q p) := by
  subst s
  have m:=List.nodup_append.mp n
  have b:=List.pairwise_append.mp o
  refine ⟨l.getLast h,fun q hq=>?_⟩
  have p:=List.getLast_mem h
  constructor
  · intro hl
    have j:= List.dropLast_concat_getLast h
    have z:=List.pairwise_append.mp (j.symm ▸ b.1 : (l.dropLast++[l.getLast h]).Pairwise lexic)
    rw [← j] at hl
    rcases List.mem_append.mp hl with hl|hl
    · exact z.2.2 q hl _ (List.mem_singleton_self _)
    have:=List.mem_singleton.mp hl;unfold lexic;grind
  intro lt
  rcases List.mem_append.mp hq with j|j
  · exact j
  have ne:=m.2.2 _ p q j
  have le:=b.2.2 _ p q j
  unfold lexic at *
  grind

variable [Field K] [OrderedRing K] {s : List (K×K)} {z:K×K→V→Prop}
  {x y:V→K}

theorem Tracks.simple (v:Tracks x y s z) (b₀:Four (Before x) a b c d) :
    Four (Simple s z) a b c d := by
  have pairing {a b} (h:Before x a b) : Simple s z a b := by
    intro i hi j hj p hp q hq a₁ a₂ b₁ b₂
    have A:=v _ hp _ a₁
    have B:=v _ hp _ a₂
    have C:=v _ hq _ b₁
    have D:=v _ hq _ b₂
    have E:=h _ hi _ hj
    unfold On at *
    have u:(p.1-q.1)*(x i-x j)=0 := by grind
    have e:p.1=q.1:=by grind
    apply Prod.ext e
    grind
  exact ⟨pairing b₀.ab,pairing b₀.ac,pairing b₀.ad,pairing b₀.bc,pairing b₀.bd,pairing b₀.cd⟩

theorem Tracks.sweeps (v:Tracks x y s z) (b₀:Four (Before x) a b c d)
    (n:s.Nodup) (o:s.Pairwise lexic) : Sweeps z s a b c d := by
  intro l r e
  by_cases emp:l=[]
  · subst l
    refine ⟨fun _ _=>False,⟨by simp,by simp⟩,?_⟩
    constructor <;> simp [Side]
  obtain ⟨p,ok⟩:=upper n o e emp
  let f:=fun i=>y i-p.1*x i
  let R:=fun i j=>f j<f i ∨ f i=f j ∧ f i≤p.2
  have k:Consistent R:=by constructor <;> unfold R <;> grind
  have pairing {a b} (h:Before x a b) : Side z s l R a b := by
    intro i hi j hj q hq u w
    have A:=v _ hq _ u
    have B:=v _ hq _ w
    have E:=h _ hi _ hj
    unfold On at *
    rw [ok q hq]
    have g:f i - f j=(p.1-q.1)*(x j-x i):=by unfold f;grind
    unfold R lexic
    by_cases m : q.1 < p.1
    · have:=OrderedRing.mul_pos (show (0:K)<p.1-q.1 by grind) (show (0:K)<x j-x i by grind)
      grind
    by_cases v : q.1=p.1
    · unfold f;grind
    have:=OrderedRing.mul_pos (show (0:K)<q.1-p.1 by grind) (show (0:K)<x j-x i by grind)
    grind
  exact ⟨R,k,pairing b₀.ab,pairing b₀.ac,pairing b₀.ad,pairing b₀.bc,pairing b₀.bd,pairing b₀.cd⟩
end
end Array101.OrderCut
#print axioms Array101.OrderCut.Tracks.sweeps
namespace Array101.OrderCut
open Lean.Grind Classical Array101.Hol Aperture101
noncomputable section
set_option maxHeartbeats 1200000
variable {V H:Type}
structure Partition (V H:Type) where
  a : List V
  b : List V
  c : List V
  d : List V
  s : List H
  z : H→V→Prop
  w : H→Nat

namespace Partition
variable (p:Partition V H)

def value := ledger p.a.length p.b.length p.c.length p.d.length

def piece (q:H) := ledger (count p.a (p.z q)) (count p.b (p.z q)) (count p.c (p.z q)) (count p.d (p.z q))

def Big (P:Family) (D:Nat) :=
  ∀N, ∃a b c d m, P a b c d m ∧ N<m ∧ m≤ledger a b c d ∧ ledger a b c d≤D*m

structure Legal (P:Family) (m:Nat) : Prop where
  src : P p.a.length p.b.length p.c.length p.d.length m
  nd : p.s.Nodup
  one : Four (Simple p.s p.z) p.a p.b p.c p.d
  order : Sweeps p.z p.s p.a p.b p.c p.d
  ac : m≤p.a.length*p.c.length
  bd : m≤p.b.length*p.d.length
  pay : m≤total p.s p.w
  shrink : ∀q∈p.s,p.w q<m
  active : ∀q∈p.s,0<ledger (count p.a (p.z q)) (count p.b (p.z q)) (count p.c (p.z q)) (count p.d (p.z q))
  recur : ∀q∈p.s,P (count p.a (p.z q)) (count p.b (p.z q)) (count p.c (p.z q)) (count p.d (p.z q)) (p.w q)
  spent : ∀q∈p.s,m-p.w q≤ledger (p.a.length-count p.a (p.z q))
    (p.b.length-count p.b (p.z q)) (p.c.length-count p.c (p.z q)) (p.d.length-count p.d (p.z q))

end Partition
end
end Array101.OrderCut

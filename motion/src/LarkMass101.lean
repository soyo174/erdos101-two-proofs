import LarkTwo101
namespace Array101.Lark
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass

variable {E:Type} {A₀:E→V→K×K} {F:E→Prop} {q₀:Role} {s₁ s₂:List V}
 {W₀ W₁:List (Quad V)} {d₀ d₁ k₀ k₁ b₀ b₁ c₀ c₁ g₀ q₁ D:Nat}

variable {𝔬:List E} {h₀:E} {X₀ Y₀:E→V→K} {W:E→Quad V→K×K} {𝔨:Nat→Nat}
variable {𝔣:List E} {z₀ z₁:E} {t₀ t₁:Nat}

def lock (T:List E) (X Y:E→V→K) (v:V) (g:E):=OrderCut.block T (seenBy X Y v) (seenBy X Y v g)
def thin (T:List E) (X Y:E→V→K) (M:Nat) (g:E) (v:V):=M*(lock T X Y v g).length<T.length
def loss (T:List E) (X Y:E→V→K) (g:E) (v p:V):=card (lock T X Y v g) X Y p < card T X Y p
def frozen (T:List E) (X Y:E→V→K) (v:V):=
  ∀g∈T,∀h∈T,seenBy X Y v g=seenBy X Y v h

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem lock_sub (T:List E) (X Y:E→V→K) (v:V) (g:E): (lock T X Y v g).Sublist T:=OrderCut.sub

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem lock_mem (u:z₀∈𝔬) (v:V):z₀∈lock 𝔬 X₀ Y₀ v z₀:=selected.mpr ⟨u,rfl⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem lower (u:𝔣.Sublist 𝔬) (v:V):card 𝔣 X₀ Y₀ v ≤ card 𝔬 X₀ Y₀ v:=by
  apply (OrderCut.nodup _ _).length_le_of_subset
  intro i hi
  obtain ⟨q,hq,rfl⟩:=bank_in.mp hi
  exact owns (u.subset hq) _

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem remains (n:¬loss 𝔬 X₀ Y₀ z₀ v p) (j:z₁∈𝔬):
    ∃h∈𝔬, seenBy X₀ Y₀ v h=seenBy X₀ Y₀ v z₀ ∧ seenBy X₀ Y₀ p h=seenBy X₀ Y₀ p z₁:=by
  let Z:=seenBy X₀ Y₀ p
  let Q:=lock 𝔬 X₀ Y₀ v z₀
  have u:Z z₁∈bank Q Z:=by
    apply Classical.byContradiction
    intro no
    have k:(Z z₁::bank Q Z).Nodup:=List.nodup_cons.mpr ⟨no,OrderCut.nodup _ _⟩
    apply n
    apply k.length_le_of_subset (l₂:=bank 𝔬 Z)
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact owns j _
    obtain ⟨i,hi,rfl⟩:=bank_in.mp h
    exact owns (select_in hi).1 _
  obtain ⟨h,m,l⟩:=bank_in.mp u
  exact ⟨h,(select_in m).1,(select_in m).2,l⟩

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem wasted (v:V) (h:known 𝔬 X₀ Y₀ k v):
    M*count 𝔬 (fun g=>thin 𝔬 X₀ Y₀ M g v)≤k*𝔬.length:=by
  let Z:=seenBy X₀ Y₀ v
  let a:=Hol.select 𝔬 (fun g=>thin 𝔬 X₀ Y₀ M g v)
  have e:a.Sublist 𝔬:=List.filter_sublist
  have c:=OrderCut.complete (s:=bank a Z) a (z:=Z) (fun _ u=>owns u _)
  refine Nat.le_trans (Nat.mul_le_mul_left M c) ?_
  rw [←total_const]
  have n:(bank a Z).length≤k:=Nat.le_trans (lower e v) h
  apply Nat.le_trans _ (Nat.mul_le_mul_right 𝔬.length n)
  apply total_le
  intro i hi
  obtain ⟨g,hg,rfl⟩:=bank_in.mp hi
  have y: (OrderCut.block a Z (Z g)).Sublist (OrderCut.block 𝔬 Z (Z g)):=e.filter _
  exact Nat.le_trans (Nat.mul_le_mul_left _ y.length_le) (Nat.le_of_lt (select_in hg).2)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem root (v:0<𝔬.length) (h:∀p∈s,known 𝔬 X₀ Y₀ k p) (kp:0<k) (M:Nat):
    ∃g∈𝔬,M*count s (thin 𝔬 X₀ Y₀ (M*k) g)≤s.length:=by
  let f:=thin 𝔬 X₀ Y₀ (M*k)
  have u:=total_le s (fun p=>M*k*count 𝔬 (fun g=>f g p))
    (k*𝔬.length) (fun p hp=>wasted p (h p hp))
  rw [total_const] at u
  simp only [count_total] at u
  rw [total_flip s 𝔬 (fun p g=>yes (f g p))] at u
  have h₀:M*total 𝔬 (fun g=>count s (f g))≤𝔬.length*s.length:=by
    simp only [count_total]
    exact Nat.le_of_mul_le_mul_left (show k*(M*_)≤k*(_*_) from by grind) kp
  apply Classical.byContradiction
  intro no
  have w:=total_mono (f:=fun _=>s.length+1) (g:=fun g=>M*count s (f g)) 𝔬
    (fun g j=>Nat.lt_of_not_ge (fun l=>no ⟨g,j,l⟩))
  rw [total_flat,total_const,Nat.mul_add,Nat.mul_one] at w
  omega


end
end Array101.Lark

#print axioms Array101.Lark.root
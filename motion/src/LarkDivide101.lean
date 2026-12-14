import LarkToll101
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

def train (T:List E) (X Y:E→V→K) (s:List V):=
  total s (card T X Y)

def rent (d B:Nat):=4*(4*d*d*B)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem train_cut (T:List E) (X Y:E→V→K) (s:List V) (z:E) (p:V):
    train (lock T X Y p z) X Y s + count s (loss T X Y z p) ≤ train T X Y s:=by
  rw [train,train,count_total,←total_plus]
  apply total_mono
  intro v _
  have k:card (lock T X Y p z) X Y v≤card T X Y v:=lower (lock_sub _ _ _ _ _) v
  simp only [loss,yes]
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem frozen_sub (u:𝔣.Sublist 𝔬) (h:frozen 𝔬 X₀ Y₀ p):
    frozen 𝔣 X₀ Y₀ p:=fun g a j b=>h g (u.subset a) j (u.subset b)

theorem any_drop {x y z L:Nat} (big:4*L≤n) (p:0<n)
    (c:n*n≤L*x) (h:x≤n+y*n+z)
    (l:4*L*y≤n) (k:4*L*z≤n*n) : False:=by
  have a:=Nat.mul_le_mul_right n big
  have b:=Nat.mul_le_mul_right n l
  have w:=Nat.mul_le_mul_left (4*L) h
  have v:=Nat.mul_le_mul_left 4 c
  have m:=Nat.mul_pos p p
  grind

theorem divide (g:Gallery 𝔬 s t X₀ Y₀ W R) (st:Strong s t d)
    (n:rent d B≤s.length) (ns:2≤s.length) (kp:0<k)
    (h:∀p∈s,known 𝔬 X₀ Y₀ k p)
    (many:s.length≤B*count s (frozen 𝔬 X₀ Y₀))
    (b:∃p∈s,¬frozen 𝔬 X₀ Y₀ p):
    ∃T:List E,T.Sublist 𝔬 ∧ 𝔬.length≤rent d B*k*T.length ∧
      rent d B*train T X₀ Y₀ s+s.length≤rent d B*train 𝔬 X₀ Y₀ s:=by
  obtain ⟨p,hp,u⟩:=b
  have ep:0<𝔬.length:=by
    apply Classical.byContradiction
    intro no
    exact u (fun _ hi=>False.elim (no (List.length_pos_of_mem hi)))
  obtain ⟨z,hz,lo⟩:=root ep h kp (rent d B)
  let H:=thin 𝔬 X₀ Y₀ (rent d B*k) z
  let P:=frozen 𝔬 X₀ Y₀
  have e:s.length*s.length≤4*d*d*B*count t (link P):=by
    have a:=Nat.mul_le_mul many (moves g hz st ns hp u)
    have j:=Nat.mul_le_mul_left (4*d*B) (st P)
    change s.length*s.length≤B*count s P*(4*d*count s (fun p=>¬P p)) at a
    grind
  by_cases q:∀v∈s,¬H v→rent d B*count s (loss 𝔬 X₀ Y₀ z v)≤s.length
  · exact False.elim (any_drop n (by omega) e (split g hz _) lo (paid g hz q))
  obtain ⟨v,j⟩:=Classical.not_forall.mp q
  
  have h₀:¬H v:=fun r=>j (fun _ q=>False.elim (q r))
  have hl:s.length≤rent d B*count s (loss 𝔬 X₀ Y₀ z v):=
    Nat.le_of_lt (Nat.lt_of_not_ge (fun b=>j (fun _ _=>b)))
  refine ⟨_,lock_sub 𝔬 X₀ Y₀ v z,Nat.le_of_not_lt h₀,?_⟩
  have j:=Nat.mul_le_mul_left (rent d B) (train_cut 𝔬 X₀ Y₀ s z v)
  rw [Nat.mul_add] at j
  exact Nat.le_trans (Nat.add_le_add_left hl _) j


end
end Array101.Lark

#print axioms Array101.Lark.divide
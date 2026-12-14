import LarkDivide101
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

theorem iterate (g:Gallery 𝔬 s t X₀ Y₀ W R) (st:Strong s t d)
    (n:rent d B≤s.length) (ns:2≤s.length) (kp:0<k)
    (h:∀p∈s,known 𝔬 X₀ Y₀ k p)
    (many:s.length≤B*count s (frozen 𝔬 X₀ Y₀))
    (dp:0<d) (bp:0<B) (mass:rent d B*train 𝔬 X₀ Y₀ s≤m*s.length):
    ∃T:List E,T.Sublist 𝔬 ∧ 𝔬.length≤(rent d B*k)^m*T.length ∧
      ∀p∈s,frozen T X₀ Y₀ p:=by
  have pos:0<rent d B*k:=by unfold rent;repeat' first|apply Nat.mul_pos|omega
  induction m generalizing 𝔬 with
  | zero=>
    rw [Nat.zero_mul] at mass
    refine ⟨𝔬,.refl _,by simp,?_⟩
    intro p hp
    apply Classical.byContradiction
    intro a
    obtain ⟨_,_,_,v⟩:=divide g st n ns kp h many ⟨p,hp,a⟩
    omega
  | succ m ih=>
    by_cases y:∃p∈s,¬frozen 𝔬 X₀ Y₀ p
    · obtain ⟨T,u,f,v⟩:=divide g st n ns kp h many y
      rw [Nat.succ_mul] at mass
      obtain ⟨F,r,i,c⟩:=ih (𝔬:=T) (fun z j=>g z (u.subset j))
        (fun p hp=>Nat.le_trans (lower u p) (h p hp))
        (Nat.le_trans many (Nat.mul_le_mul_left _ (count_sub _ (fun _ a=>frozen_sub u a))))
        (by omega)
      refine ⟨F,r.trans u,Nat.le_trans f ?_,c⟩
      rw [Nat.pow_succ,Nat.mul_comm _ (rent d B*k),Nat.mul_assoc (rent d B*k) _ _]
      exact Nat.mul_le_mul_left _ i
    exact ⟨𝔬,.refl _,Nat.le_mul_of_pos_left _ (Nat.pow_pos pos),
      fun p hp=>Classical.byContradiction (fun q=>y ⟨p,hp,q⟩)⟩

theorem uniform (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃N q:Nat,0<q ∧
    ∀{E:Type} {T:List E} {s:List V} {t:List (Quad V)} {X Y:E→V→K} {W:E→Quad V→K×K},
      N≤s.length→Gallery T s t X Y W R→Strong s t d→
      s.length≤B*count s (frozen T X Y)→
      ∃F:List E,F.Sublist T ∧ T.length≤q*F.length ∧ ∀p∈s,frozen F X Y p:=by
  obtain ⟨n,z⟩:=coordinate law cg bar cp R d B rp dp bp
  obtain ⟨k,kp,f⟩:=z 1
  have pos:0<rent d B*k:=by unfold rent;repeat' first|apply Nat.mul_pos|omega
  refine ⟨n+rent d B+2,(rent d B*k)^(rent d B*k),Nat.pow_pos pos,?_⟩
  intro E T s t X Y W n₀ g st many
  by_cases e:0<T.length
  · obtain ⟨z,hz⟩:=List.exists_mem_of_length_pos e
    have small:∀p∈s,frozen T X Y p→known T X Y 1 p:=by
      intro p _ h
      apply (OrderCut.nodup _ _).length_le_of_subset (l₂:=[seenBy X Y p z])
      intro i hi
      obtain ⟨b,hb,rfl⟩:=bank_in.mp hi
      exact List.mem_singleton.mpr (h _ hb _ hz)
    have h:=f z hz (by omega) g st
      (Nat.le_trans many (Nat.mul_le_mul_left _ (count_mono s small)))
    have w:train T X Y s≤s.length*k:=total_le _ _ _ h
    refine iterate g st (by omega) (by omega) kp h many dp bp ?_
    exact Nat.le_trans (Nat.mul_le_mul_left _ w) (by grind)
  have l:T.length=0:=by omega
  exact ⟨T,.refl _,by omega,fun _ _ _ hi=>False.elim (e (List.length_pos_of_mem hi))⟩

theorem finite (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d B:Nat) (rp:0≤R) (dp:0<d) (bp:0<B):
    ∃N q:Nat,0<q ∧
    ∀{E:Type} {T:List E} {s:List V} {t:List (Quad V)} {X Y:E→V→K} {W:E→Quad V→K×K},
      N≤s.length→Gallery T s t X Y W R→Strong s t d→
      s.length≤B*count s (frozen T X Y)→T.Nodup→
      (∀g∈T,∀h∈T,(∀p∈s,seenBy X Y p g=seenBy X Y p h)→g=h)→T.length≤q:=by
  obtain ⟨N,q,qp,f⟩:=uniform law cg bar cp R d B rp dp bp
  refine ⟨N,q,qp,?_⟩
  intro E T s t X Y W n g st h nd a
  obtain ⟨F,i,l,c⟩:=f n g st h
  suffices F.length≤1 from Nat.le_trans l (Nat.le_trans (Nat.mul_le_mul_left q this)
    (Nat.le_of_eq (Nat.mul_one q)))
  by_cases z:0<F.length
  · obtain ⟨u,j⟩:=List.exists_mem_of_length_pos z
    exact (nd.sublist i).length_le_of_subset (l₂:=[u]) (fun _ h=>List.mem_singleton.mpr
      (a _ (i.subset h) u (i.subset j) (fun p hp=>c _ hp _ h _ j)))
  omega

end
end Array101.Lark

#print axioms Array101.Lark.finite
import LarkDraft101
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

def Short (V:Type) (R:K) (D m k q:Nat):=
  ∀ {I:Type} {T:List I} {s:List V} {t:List (Quad V)} {X Y:I→V→K} {W:I→Quad V→K×K},
    Gallery T s t X Y W R→Strong s t D→s.length=m→m≤2*D*count s (known T X Y k)→
    ∀p∈s,known T X Y q p

theorem short (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (rp:0≤R) (dp:0<D):
    ∃N:Nat,∀k n:Nat,∃q:Nat,∀m,N≤m→m≤n→Short V R D m k q:=by
  obtain ⟨N,w⟩:=recover law cg bar cp R (2*D) D rp (by omega) dp
  refine ⟨N,?_⟩
  intro k n
  have a (m:Nat):∃q:Nat,N≤m→Short V R D m k q:=by
    by_cases h:N≤m
    · obtain ⟨q,F,l,u⟩:=w m h
      refine ⟨(k+1)^m*q,?_⟩
      intro _ E T s t X Y W c g b d p hp
      obtain ⟨J,size,ok⟩:=menu k T X Y s
      let U:=Hol.select s (known T X Y k)
      have j:U.length≤m:=Nat.le_trans (Abel.cntCap s _) (Nat.le_of_eq b)
      have ub:J.length≤(k+1)^m:=Nat.le_trans size
        (Nat.le_trans (Nat.pow_le_pow_left (by omega:k≤k+1) U.length)
          (Nat.pow_le_pow_right (by omega:0<k+1) j))
      let f:=fun a:List (K×K)=>if a.length≤m then F a else []
      have y:(J.flatMap f).length≤(k+1)^m*q:=by
        refine Nat.le_trans (band J (fun a _=>?_)) (Nat.mul_le_mul_right _ ub)
        by_cases v:a.length≤m
        · simpa [f,v] using l a v
        simp [f,v]
      apply Nat.le_trans _ y
      apply (OrderCut.nodup _ _).length_le_of_subset
      intro z hz
      obtain ⟨a,ha,rfl⟩:=bank_in.mp hz
      let L:=U.map (sky (X a) (Y a))
      have ml:L.length≤m:=by unfold L;rw [List.length_map];exact j
      refine List.mem_flatMap.mpr ⟨L,ok _ ha,?_⟩
      rw [show f L=F L by simp [f,ml]]
      refine u (c _ ha) g b ml (Nat.le_trans d (Nat.mul_le_mul_left _ ?_)) p hp
      exact count_mono _ (fun _ v r=>List.mem_map_of_mem
        (show _∈U from selected.mpr ⟨v,r⟩))
    exact ⟨0,fun z=>False.elim (h z)⟩
  induction n with
  | zero=>
    obtain ⟨q,j⟩:=a 0
    refine ⟨q,?_⟩
    intro m h p
    have:=Nat.eq_zero_of_le_zero p
    subst m;exact @j h
  | succ n ih=>
    obtain ⟨u,g⟩:=a (n+1)
    obtain ⟨v,j⟩:=ih
    refine ⟨u+v,?_⟩
    intro m h a E T s t X Y W c w b d p hp
    by_cases r:m≤n
    · exact Nat.le_trans (j m h r c w b d _ hp) (Nat.le_add_left ..)
    have z:m=n+1:=by omega
    subst z
    exact Nat.le_trans (g h c w b d _ hp) (Nat.le_add_right ..)

theorem narrow (raw:Raw s t x y w R) (A:V→Prop)
    (touch:∀e∈t,∃i:Role,A (name i e)):
    t.length≤count s A*s.length:=by
  let U:=Hol.select s A
  have goal(e:Quad V):∃a:V×V,e∈t→a∈box U s∧attends e a.1∧attends e a.2∧a.1≠a.2:=by
    by_cases h:e∈t
    · obtain ⟨i,u⟩:=touch e h
      obtain ⟨j,k⟩:∃j:Role,i≠j:=by
        cases i
        · exact ⟨.B,by intro a;cases a⟩
        all_goals exact ⟨.A,by intro a;cases a⟩
      exact ⟨(name i e,name j e),fun _=>⟨mem_box.mpr
        ⟨selected.mpr ⟨designate raw.gr i _ h,u⟩,designate raw.gr j _ h⟩,
        chosen _ _,chosen _ _,role_distinct (raw.gr.g.properE _ h) k⟩⟩
    exact ⟨(e.a,e.b),fun v=>False.elim (h v)⟩
  let f:=fun e=>(goal e).choose
  have z(e)(h:e∈t):f e∈box U s∧attends e (f e).1∧attends e (f e).2∧(f e).1≠(f e).2:=
    (goal _).choose_spec h
  change t.length≤U.length*s.length
  rw [←box_length]
  refine charge (f:=f) raw.gr.nd (fun _ h=>(z _ h).1) ?_
  intro e he g hg v
  exact Variation.two_labels raw.gr raw.sh raw.gp he hg
    (z _ he).2.1 (v.symm ▸ (z _ hg).2.1) (z _ he).2.2.1 (v.symm ▸ (z _ hg).2.2.1)
    (z _ he).2.2.2


end
end Array101.Lark

#print axioms Array101.Lark.short
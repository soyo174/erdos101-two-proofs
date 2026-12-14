import BirdLimit101
namespace Array101.Bird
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
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

open Array101.Chime
open Aperture101.Motion (Diff Flux Keeps)
variable {s₁ s₂:List V} {r r' r₁ r₂:List K} {q₁ D H₀ g₀ b h₀:Nat} {T₁' : List (Quad V)}

variable {W₀:List (Quad V)} {Δ:Quad V→Quad V→Nat} {i₀ j₀:Step V}
  {𝔞 𝔟:List (Step V)} {g:Step V→Nat} {x' y':V→K} {w':Quad V→K×K}

abbrev Canvas (V K:Type):=Step V → (V→K) → (V→K) → (Quad V→K×K) → Prop

variable {𝒞 : Canvas V K}

def score (U:K→Prop) (i:Step V) (x y:V→K) (w:Quad V→K×K):=
  cost U (values i.labels i.marks x y w)

def Estate (R:K) (x y:V→K) (w:Quad V→K×K) (a:List (Step V)) (C:Canvas V K):=
  (∀i∈a,C i x y w) ∧
  (∀i∈a,∀x' y' w',C i x' y' w'→Raw i.labels i.marks x' y' w' R) ∧
  (∀i∈a,∀j∈a,j.marks⊆i.marks→j.labels⊆i.labels→∀x' y' w',C i x' y' w'→C j x' y' w')

def Crown (U:K→Prop) (C:Canvas V K) (i:Step V) (x y:V→K) (w:Quad V→K×K):=
  C i x y w ∧ ∀x' y' w',C i x' y' w'→score U i x' y' w'≤score U i x y w

def Energy (U:K→Prop) (C:Canvas V K) (i:Step V) (k:Nat):=
  (∃x' y' w',C i x' y' w' ∧ score U i x' y' w'=k) ∧
  ∀x' y' w',C i x' y' w'→score U i x' y' w'≤k

theorem top {n:Nat} {P:Nat→Prop} (e:∃k,P k) (h:∀k,P k→k≤n) :
    ∃k,P k∧∀i,P i→i≤k:=by
  induction n with
  | zero=>obtain ⟨i,v⟩:=e;exact ⟨i,v,fun j u=>Nat.le_trans (h j u) (Nat.zero_le i)⟩
  | succ n ih=>
    by_cases j:P (n+1)
    · exact ⟨_,j,h⟩
    exact ih (fun k a=>Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (h k a) (fun q=>j (Eq.mp (congrArg P q) a))))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem energies (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞)
    (r:Room V R d H₀ B N) (U:K→Prop) (a:Estate R x y w 𝔞 𝒞):
    ∃g:Step V→Nat, ∀i∈𝔞,g i≤8192*d ∧ Energy U 𝒞 i (g i) :=by
  have term (i:Step V):∃k,i∈𝔞→k≤8192*d ∧ Energy U 𝒞 i k:=by
    by_cases z:i∈𝔞
    · have f:=(co.cells i z).2.2.1
      let P:=fun k=>∃x' y' w',𝒞 i x' y' w' ∧ score U i x' y' w'=k
      have m:∀k,P k→k≤8192*d:=by
        rintro k ⟨x',y',w',p,rfl⟩
        exact (r f.low (a.2.1 _ z _ _ _ p) f.exp f.thick).2 U
      obtain ⟨k,u,v⟩:=top (P:=P) ⟨_,x,y,w,a.1 _ z,rfl⟩ m
      exact ⟨k,fun _=>⟨m _ u,u,fun x' y' w' p=>v _ ⟨x',y',w',p,rfl⟩⟩⟩
    exact ⟨0,fun q=>False.elim (z q)⟩
  exact ⟨fun i=>(term i).choose,fun i=>(term i).choose_spec⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem crop (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞) (v:𝔟.Sublist 𝔞):
    Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔟:=⟨fun _ i=>co.cells _ (v.subset i),co.next.sublist v⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem eligible (co:Cohort x y w R Δ d H₀ N B q₁ b W₀ e 𝔞) (J:Canvas V K)
    (h:∀i∈𝔞,J i x y w):
    ∃𝒟:Canvas V K,Estate R x y w 𝔞 𝒟 ∧
      ∀i∈𝔞,∀x' y' w',𝒟 i x' y' w' ↔
        ∀j∈𝔞,j.marks⊆i.marks→j.labels⊆i.labels→
          Raw j.labels j.marks x' y' w' R ∧ J j x' y' w':=by
  let C:Canvas V K:=fun i x' y' w'=>∀j∈𝔞,j.marks⊆i.marks→j.labels⊆i.labels→
    Raw j.labels j.marks x' y' w' R ∧ J j x' y' w'
  refine ⟨C,⟨?_,?_,?_⟩,fun _ _ _ _ _=>Iff.rfl⟩
  · exact fun _ _ j hj _ _=>⟨(co.cells j hj).2.2.1.raw,h j hj⟩
  · exact fun i hi _ _ _ u=>(u i hi (.refl _) (.refl _)).1
  exact fun _ _ _ _ m v _ _ _ u j hj i k=>u j hj (i.trans m) (k.trans v)


end
end Array101.Bird

#print axioms Array101.Bird.energies
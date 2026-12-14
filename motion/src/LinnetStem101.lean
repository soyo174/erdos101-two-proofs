import LarkFinite101
import BirdChain101
namespace Array101.Linnet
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

open Array101.Lark Array101.Bird
open Aperture101.Motion (Jet)
variable {J₀:V→Jet K} {A₁ A₂ U Q:V→Prop} {V₁:List V} {E₁:List (Quad V)}

structure Care (s:List V) (t:List (Quad V)) (R:K) (P:V→Prop) (k:Nat) (p:V):Prop where
  pins:∀{x y:V→K} {w:Quad V→K×K} {J:V→Jet K},
    Raw s t x y w R→Travel t x w J→(∀i∈s,P i→still J i)→still J p
  menus:∀{E:Type} {T:List E} {X Y:E→V→K} {W:E→Quad V→K×K},∀g∈T,
    Gallery T s t X Y W R→(∀i∈s,P i→frozen T X Y i)→known T X Y k p

def Ticket (s:List V) (t:List (Quad V)) (R:K) (P:V→Prop) (k:Nat) (p:V):=
  ∃u:List V,u⊆s ∧ p∈u ∧ u.length≤k ∧ ∀U:V→Prop,(∀i∈u,U i)→
    Care (Hol.select s U) (Hol.select t (full U)) R P k p

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Care.weaken (f:Care s t R P k p) (a:k≤n):Care s t R P n p where
  pins g j m:=f.pins g j m
  menus i hi c m:=Nat.le_trans (f.menus i hi c m) a

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Ticket.weaken (f:Ticket s t R P k p) (a:k≤n):Ticket s t R P n p:=by
  obtain ⟨u,us,j,v,c⟩:=f
  exact ⟨u,us,j,Nat.le_trans v a,fun U hu=>(c U hu).weaken a⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem penny (a:p∈s) (b:P p):Ticket s t R P 1 p:=by
  refine ⟨[p],by simpa,by simp,by simp,?_⟩
  intro U u
  have h:p∈Hol.select s U:=selected.mpr ⟨a,u p (by simp)⟩
  refine ⟨fun _ _ f=>f p h b,?_⟩
  intro E T X Y W z hz _ f
  apply (OrderCut.nodup _ _).length_le_of_subset (l₂:=[seenBy X Y p z])
  intro i hi
  obtain ⟨r,hr,rfl⟩:=bank_in.mp hi
  exact List.mem_singleton.mpr (f _ h b _ hr _ hz)

theorem included {I:Type} {u v:List I} {a:I→Prop}
    (s:u.Sublist v) (i:∀p∈u,a p):u.Sublist (Hol.select v a):=by
  have e:Hol.select u a=u:=List.filter_eq_self.mpr (fun p h=>decide_eq_true (i p h))
  exact e ▸ (show (Hol.select u a).Sublist (Hol.select v a) from s.filter _)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem collect (P:V→Prop) (t:List (Quad V)) (R:K) (k:Nat)
    (sub:s₁⊆s) (a:∀v∈s₁,Q v→Ticket s t R P k v):
    ∃u:List V,u⊆s ∧ s₁⊆u ∧ u.length≤(k+1)*s₁.length ∧
      ∀U:V→Prop,(∀i∈u,U i)→∀i∈s₁,Q i→Care (Hol.select s U) (Hol.select t (full U)) R P k i:=by
  induction s₁ with
  | nil=>exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons v l ih=>
    have hv:v∈s:=sub List.mem_cons_self
    obtain ⟨u,us,il,sz,ok⟩:=ih (fun _ e=>sub (List.mem_cons_of_mem _ e))
      (fun _ h=>a _ (List.mem_cons_of_mem _ h))
    have w:∃r:List V,r⊆s ∧ v∈r ∧ r.length≤k+1 ∧ ∀U:V→Prop,(∀i∈r,U i)→
        Q v→Care (Hol.select s U) (Hol.select t (full U)) R P k v:=by
      by_cases d:Q v
      · obtain ⟨r,rs,vr,c,h⟩:=a v List.mem_cons_self d
        exact ⟨r,rs,vr,by omega,fun U f _=>h U f⟩
      exact ⟨[v],by simpa,by simp,by simp,fun _ _ b=>False.elim (d b)⟩
    obtain ⟨r,rs,vr,c,h⟩:=w
    refine ⟨r++u,?_,?_,?_,?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun a=>rs a) (fun a=>us a)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|b
      · exact List.mem_append.mpr (.inl vr)
      exact List.mem_append.mpr (.inr (il b))
    · rw [List.length_append,List.length_cons,Nat.mul_succ];omega
    intro U b i hi
    rcases List.mem_cons.mp hi with rfl|g
    · exact h U (fun _ e=>b _ (List.mem_append.mpr (.inl e)))
    exact ok U (fun _ e=>b _ (List.mem_append.mpr (.inr e))) i g

end
end Array101.Linnet

#print axioms Array101.Linnet.collect
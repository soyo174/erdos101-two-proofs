import LarkMass101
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

def stays (T:List E) (X Y:E→V→K) (W:E→Quad V→K×K) (z:E) (e:Quad V) (p:V):=
  ∀h∈T,Y h p=(W z e).1*X h p+(W z e).2

theorem exact_line (g:Gallery 𝔬 s t X₀ Y₀ W R)
    (m:z₀∈𝔬) (n:z₁∈𝔬) (h:e∈t)
    (k:wide (fun q=>seenBy X₀ Y₀ q z₁=seenBy X₀ Y₀ q z₀) e):
    W z₁ e=W z₀ e:=by
  obtain ⟨i,j,ij,u,v⟩:=k
  have a (p) (c:attends e p) (eq:seenBy X₀ Y₀ p z₁=seenBy X₀ Y₀ p z₀):
      (W z₀ e).1*X₀ z₀ p+(W z₀ e).2=(W z₁ e).1*X₀ z₀ p+(W z₁ e).2:=by
    have x:=(g _ n).sh _ h _ c
    rw [←(g _ m).sh _ h _ c]
    simp only [seenBy,sky,Prod.ext_iff] at eq
    rwa [eq.1,eq.2] at x
  have y:=a _ (chosen i _) u
  have z:=a _ (chosen j _) v
  have b:=gap_apart (g _ m).gp h ij
  have q:((W z₀ e).1-(W z₁ e).1)*(X₀ z₀ (name i e)-X₀ z₀ (name j e))=0:=by grind
  apply Prod.ext <;> grind

theorem put (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬) (h:e∈t) (k:wide (frozen 𝔬 X₀ Y₀) e)
    (u:attends e p):stays 𝔬 X₀ Y₀ W z₀ e p:=by
  intro z hz
  obtain ⟨i,j,a,b,c⟩:=k
  rw [←exact_line g m hz h ⟨i,j,a,b _ hz _ m,c _ hz _ m⟩]
  exact (g _ hz).sh _ h _ u

theorem stuck (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬)
    (h:e∈t) (j:f∈t) (a:attends e p) (b:attends f p)
    (u:stays 𝔬 X₀ Y₀ W z₀ e p) (v:stays 𝔬 X₀ Y₀ W z₀ f p)
    (n:e≠f):frozen 𝔬 X₀ Y₀ p:=by
  have r:=g _ m
  have d:(W z₀ e).1≠(W z₀ f).1:=fun k=>n (Variation.equal_gradient r.gr r.sh h j a b k)
  intro z hz t ht
  have u₁:=u z hz
  have u₂:=u t ht
  have v₁:=v z hz
  have v₂:=v t ht
  have q:((W z₀ e).1-(W z₀ f).1)*(X₀ z p-X₀ t p)=0:=by grind
  simp only [seenBy,sky,Prod.ext_iff]
  grind

theorem moves (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬) (st:Strong s t d)
    (ns:2≤s.length) (h:p∈s) (v:¬frozen 𝔬 X₀ Y₀ p):
    s.length≤4*d*count s (fun q=>¬frozen 𝔬 X₀ Y₀ q):=by
  apply Nat.le_of_not_lt
  intro lo
  obtain ⟨e,he,a,c,f,hf,b,j,n⟩:=twice (g _ m) st ns h v lo
  exact v (stuck g m he hf a b (put g m he c a) (put g m hf j b) n)

def weak (T:List E) (X Y:E→V→K) (W:E→Quad V→K×K) (z:E) (e:Quad V):=
  ∃p,attends e p ∧ ¬frozen T X Y p ∧ stays T X Y W z e p

theorem slender (g:Gallery 𝔬 s t X₀ Y₀ W R) (m:z₀∈𝔬):
    count t (weak 𝔬 X₀ Y₀ W z₀) ≤ s.length:=by
  let l:=Hol.select t (weak 𝔬 X₀ Y₀ W z₀)
  have z(e:Quad V):∃p:V,e∈l→attends e p ∧ ¬frozen 𝔬 X₀ Y₀ p ∧ stays 𝔬 X₀ Y₀ W z₀ e p:=by
    by_cases k:e∈l
    · obtain ⟨v,a⟩:=(select_in k).2
      exact ⟨_,fun _=>a⟩
    exact ⟨e.a,fun q=>False.elim (k q)⟩
  let F:=fun e=>(z e).choose
  have x(e)(he:e∈l):attends e (F e)∧ ¬frozen 𝔬 X₀ Y₀ (F e) ∧ stays 𝔬 X₀ Y₀ W z₀ e (F e):=
    (z e).choose_spec he
  have r:=(g _ m).gr
  change l.length ≤ _
  refine charge (f:=F) (r.nd.sublist List.filter_sublist)
    (fun _ h=>incident_mem r (select_in h).1 (x _ h).1) ?_
  intro e he f hf eq
  exact Classical.byContradiction (fun n=>(x _ he).2.1 (stuck g m (select_in he).1
    (select_in hf).1 (x _ he).1 (eq.symm ▸ (x _ hf).1) (x _ he).2.2 (eq.symm ▸ (x _ hf).2.2) n))


end
end Array101.Lark

#print axioms Array101.Lark.slender
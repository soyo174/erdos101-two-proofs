import GlassCrawl101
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

def seenBy (X Y:E→V→K) (p:V) (g:E):=sky (X g) (Y g) p
def card (T:List E) (X Y:E→V→K) (p:V):=(bank T (seenBy X Y p)).length
def known (T:List E) (X Y:E→V→K) (k:Nat) (p:V):=card T X Y p≤k
def Gallery (T:List E) (s:List V) (t:List (Quad V)) (X Y:E→V→K)
    (W:E→Quad V→K×K) (R:K):=∀g∈T,Raw s t (X g) (Y g) (W g) R

def chart (T:List E) (X Y:E→V→K) (k:Nat) (p:V) :=
  if known T X Y k p then bank T (seenBy X Y p) else []

def choices {U:Type} (u:V→List U):List V→List (List U)
  | []=>[[]]
  | i::l=>(u i).flatMap (fun z=>(choices u l).map (z::·))

theorem enter {U:Type} {z:V→U} {u:V→List U}
    (h:∀p∈s,z p∈u p): s.map z∈choices u s:=by
  induction s with
  | nil=>simp [choices]
  | cons i l ih=>
    rw [choices,List.map_cons]
    exact List.mem_flatMap.mpr ⟨z i,h _ List.mem_cons_self,
      List.mem_map.mpr ⟨l.map z,ih (fun _ a=>h _ (List.mem_cons_of_mem _ a)),rfl⟩⟩

theorem band {I J:Type} {f:I→List J} (L:List I) (big:∀q∈L,(f q).length≤n):
    (L.flatMap f).length≤L.length*n:=by
  induction L with
  | nil=>simp
  | cons q l ih=>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have:=big q List.mem_cons_self
    have v:=ih (fun _ h=>big _ (List.mem_cons_of_mem _ h))
    omega

theorem length_choices {U:Type} (u:V→List U) (s:List V)
    (h:∀p,(u p).length≤k):(choices u s).length≤k^s.length:=by
  induction s with
  | nil=>simp [choices]
  | cons i l ih=>
    rw [choices,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (band (f:=fun z=>(choices u l).map (z::·)) (n:=k^l.length) (u i) (fun _ _=>by rw [List.length_map];exact ih)) (Nat.mul_le_mul_right _ (h i))

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem menu (k:Nat) (T:List E) (X Y:E→V→K) (s:List V):
    ∃L:List (List (K×K)),L.length≤k^(count s (known T X Y k)) ∧
      ∀g∈T,(Hol.select s (known T X Y k)).map (sky (X g) (Y g))∈L:=by
  refine ⟨choices (chart T X Y k) (Hol.select s (known T X Y k)),length_choices _ _ ?_,?_⟩
  · intro p
    unfold chart
    by_cases h:known T X Y k p
    · rw [if_pos h];exact h
    simp only [if_neg h,List.length_nil,Nat.zero_le]
  intro g hg
  apply enter
  intro p hp
  rw [chart,if_pos (select_in hp).2]
  exact owns hg (seenBy X Y p)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Gallery.on (u:Gallery 𝔬 s t X₀ Y₀ W R)
    (i:s₁.Sublist s) (j:l.Sublist t) (r:Raw s₁ l x y w R):
    Gallery 𝔬 s₁ l X₀ Y₀ W R:=by
  intro g hg
  have p:=u g hg
  have v:Safe s (X₀ g) (Y₀ g) (X₀ g):=⟨fun _ _ _ _ a=>a,fun _ _ _ _ _ _ a=>a⟩
  exact ⟨p.gr.restrict i j r.gr.g.vertices,v.thin p.th p.gr.nv i,
    fun _ h=>p.sh _ (j.subset h),fun _ h _ b=>p.gp _ (j.subset h) _ (j.subset b),
    fun _ h=>p.bx _ (i.subset h)⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Gallery.sub (u:Gallery 𝔬 s t X₀ Y₀ W R)
    (j:l.Sublist t):Gallery 𝔬 s l X₀ Y₀ W R:=by
  intro g hg
  have p:=u g hg
  exact ⟨p.gr.restrict (.refl _) j (fun _ h=>p.gr.g.vertices _ (j.subset h)),p.th,
    fun _ h=>p.sh _ (j.subset h),fun _ h _ b=>p.gp _ (j.subset h) _ (j.subset b),p.bx⟩


end
end Array101.Lark

#print axioms Array101.Lark.menu
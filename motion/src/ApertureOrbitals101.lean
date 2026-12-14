import AperturePlanet101
import PalmChart101
/- Join countably many avoidable angular charts to the same sparse orbit. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

variable {l':Role} {z':Nat→Quad V}

open Array101.Abel.Palette

abbrev Relation (K : Type) := K→K→K→K→Prop

def Hood (F:Relation K) (δ a b c d:K) : Prop :=
  ∃i j k l:K, F i j k l ∧ Box δ (a-i) ∧ Box δ (b-j) ∧ Box δ (c-k) ∧ Box δ (d-l)

def ExactRegion (F:Relation K) :=
  ∀a b c d:K, (∀δ:K,0<δ→Hood F δ a b c d) → F a b c d

def incident (F:Relation K) (v:Role→K) := F (v .A) (v .B) (v .C) (v .D)

def requestChart (F:Relation K) (A:Ultra) (R:Nat→Sheet V K B D) (z:Nat→Quad V) :=
  ∃(v:Role→K) (t:K), Person A R z v t ∧ incident F v

variable {F:Relation K}

theorem near_focus (f:ExactRegion F) (h:Focus (Hood F) α β γ κ) :
    F α β γ κ := by
  apply f
  intro ε p
  obtain ⟨d,q,eq⟩:=scale_down (w:=2) (by grind) p
  obtain ⟨s,_,i,u,v,z,r,o,a,b,c,e⟩:=h d q
  obtain ⟨x,y,l,m,r,lx,ly,ll,lm⟩:=o
  refine ⟨x,y,l,m,r,?_⟩
  unfold Box at *
  grind

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avoids_fence (l:Ready R) (hd:0<D) (hb:0<B)
    (av:Avoid V (Hood F)) : Fence A R (requestChart F A R) := by
  intro Q q
  have h:=Nat.mul_pos (by decide:0<4) hd
  obtain ⟨m,δ,r,v⟩:=av (4*D*Q) B (Nat.mul_pos h q) hb
  refine ⟨fun n=>holds (Hood F) δ (R n).x,A.tails ⟨m,?_⟩,?_⟩
  · intro n nm
    have a := (R n).all
    have gr := a.arena.graph
    have sub := gr.restrict (List.Sublist.refl _) a.sub
      (fun _ i=>gr.g.vertices _ (a.sub.subset i))
    have sh : Shines (R n).W (R n).x (R n).y (R n).Z :=
      fun _ i=>a.arena.shines _ (a.sub.subset i)
    have gp : Gap dots (R n).W (R n).x :=
      fun _ i _ v=>a.arena.gap _ (a.sub.subset i) _ (a.sub.subset v)
    have ct:=v (Nat.le_trans nm (Nat.le_trans (Nat.le_succ _) (l n)))
      sub a.thin sh gp a.arena.box δ r (Std.le_refl _)
    rw [Nat.mul_assoc (4*D) Q] at ct
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_lt ct) a.dense) h
  rintro z _ ⟨v,t,h,g⟩
  apply A.more (A.both (h.witnessed .A δ r) (A.both (h.witnessed .B δ r)
    (A.both (h.witnessed .C δ r) (h.witnessed .D δ r))))
  exact fun _ s=>⟨_,_,_,_,g,s⟩

def chart_pool (A:Ultra) (R:Nat→Sheet V K B D) (U:List (Relation K)) (z:Nat→Quad V) :=
  ∃F∈U,Avoid V (Hood F) ∧ requestChart F A R z

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pool_fence (l:Ready R) (hd:0<D) (hb:0<B) (U:List (Relation K)) :
    Fence A R (chart_pool A R U) := by
  unfold chart_pool
  refine Fence.finite _ fun F _=>?_
  by_cases f:Avoid V (Hood F)
  · exact (avoids_fence l hd hb f).mono (fun _ _ h=>h.2)
  exact (Fence.empty _ _).mono (fun _ _ h=>f h.1)

def avoidsEvery (V:Type) (U:Nat→List (Relation K)) (v:Role→K) :=
  ∀j,∀F∈U j,Avoid V (Hood F)→¬incident F v

theorem satellites (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (l:Ready R) (hd:0<D) (hb:0<B) (u:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V K)) (U:Nat→List (Relation K)) :
    ∃(z:Nat→Quad V) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        StarChart cp (extend R L seed) A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V U (v w) := by
  obtain ⟨z,a,v,h,o,c,r⟩:=starfield cg bar cp l hd hb u ls gnd hp few
    (fun j z=>other j z ∨ chart_pool A R (U j) z)
    (fun j=>(d j).or (pool_fence l hd hb _)) seed
  exact ⟨z,a,v,h,o,fun w j h=>c w j (.inl h),fun w=>⟨(r w).1,(r w).2,
    fun j F g d b=>c w j (.inr ⟨F,g,d,v w,a w,(r w).2.toPerson,b⟩)⟩⟩

variable {U:Nat→List (Relation K)}
theorem avoidsEvery.curved (h:avoidsEvery V U v)
    (bar:Barrier V K) (cg:Cages V K) (cp:Supremum K) (m:F∈U n)
    (w:Curved (Hood F)) : ¬ incident F v := h _ _ m (w.avoid bar cg cp)

theorem avoidsEvery.flat (h:avoidsEvery V U v)
    (bar:Barrier V K) (cg:Cages V K) (cp:Supremum K) (m:F∈U n)
    {G:Type} [IntModule G] {X Y Z:K→G} (law:Array101.Abel.NoCode V K)
    (w:FlatCode (Hood F) X Y Z) : ¬ incident F v := h _ _ m (w.avoid law bar cg cp)
end
end Aperture101.Meridian

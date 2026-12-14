import ApertureBower101
/- A bounded finite algebraic witness cannot destroy all triples over a moving dual center. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {V₀:Type}

open CapVal101 CapViewAD101 Variation Array101.Hol
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
variable {B D p:Nat} {R:Nat→Sheet V₀ K B D} {z₀:Nat→Quad V₀}

def Dusk (S:K→Prop) (J:Nat→List K) (k:Nat) (s:List K) (θ:Role→K) :=
  ∀p:Role,∃i j l:Role,i≠j ∧ i≠l ∧ j≠l ∧ i≠p ∧ j≠p ∧ l≠p ∧
    Fissure S J k s [θ i,θ j,θ l]

theorem dims (cp:Supremum K) (g:Listed S J) (h:¬Constellation (Gen S s) θ) :
    ∃k,Dusk S J k s θ:=by
  let P := fun k p=>∃i j l:Role,i≠j ∧ i≠l ∧ j≠l ∧ i≠p ∧ j≠p ∧ l≠p ∧
    Fissure S J k s [θ i,θ j,θ l]
  have grow (p:Role) (b c:Nat) (le:b≤c) (e:P b p):P c p:=by
    obtain ⟨i,j,l,a,b,c,t,u,v,d⟩:=e
    exact ⟨i,j,l,a,b,c,t,u,v,d.grow le⟩
  have any_p (p:Role):∃k,P k p:=by
    apply Classical.byContradiction;intro no
    apply h;refine ⟨p,?_⟩
    intro i j l a b c t u v
    apply Classical.byContradiction
    intro e
    obtain ⟨k,r⟩:=exists_fissure cp g e
    exact no ⟨k,i,j,l,a,b,c,t,u,v,r⟩
  obtain ⟨k,m⟩:=uniform roster P grow (fun p _=>any_p p)
  exact ⟨k,fun p=>m p (all_names p)⟩

def Eclipse (S:K→Prop) (J:Nat→List K) (k:Nat) : Mobile K :=
  fun r t ε a b c d => ∃ u v:K,∃ w:Role→K, Dusk S J k [u,v] w ∧
    Box ε (r-u) ∧ Box ε (t-v) ∧
    Box ε (a-w .A) ∧ Box ε (b-w .B) ∧ Box ε (c-w .C) ∧ Box ε (d-w .D)

def Bonds (S:K→Prop) (J:Nat→List K) (k:Nat) (r t:K) (θ:Role→K)
    (ε:K) (u v:K) (w:Role→K) :=
  Dusk S J k [u,v] w ∧
  Box (ε+ε) (u-r) ∧ Box (ε+ε) (v-t) ∧
    ∀i:Role,Box (ε+ε) (w i-θ i)

theorem find_bonds (d:Focus (localTask (Eclipse S J k) r t) (θ .A) (θ .B) (θ .C) (θ .D))
    (p:0<x) : ∃g:K×K×(Role→K),Bonds S J k r t θ x g.1 g.2.1 g.2.2:=by
  obtain ⟨δ,h,le,j₁,j₂,j₃,j₄,⟨u,v,ξ,q,w,a,b,e⟩,m₁,m₂,m₃,m₄⟩:=d x p
  obtain ⟨u',v',l,c,z₁,z₂,y₁,y₂,y₃,y₄⟩:=e
  refine ⟨(u',v',l),c,?_,?_,?_⟩
  · change Box _ (u'-r);unfold Box at z₁ q ⊢;grind
  · change Box _ (v'-t);unfold Box at z₂ w ⊢;grind
  intro i
  change Box _ (l i-θ i)
  cases i
  · unfold Box at y₁ m₁ ⊢;grind
  · unfold Box at y₂ m₂ ⊢;grind
  · unfold Box at y₃ m₃ ⊢;grind
  · unfold Box at y₄ m₄ ⊢;grind

theorem eclipse_shut (cp:Supremum K)
    (d:Focus (localTask (Eclipse S J k) r t) (θ .A) (θ .B) (θ .C) (θ .D)) :
    ¬ Constellation (Gen S [r,t]) θ:=by
  obtain ⟨e,p⟩:=Classical.axiomOfChoice fun n=>find_bonds d (tiny_pos K n)
  have a:Follows free (fun n=>(e n).1) r:=double_tiny cp (fun n=>(p n).2.1)
  have b:Follows free (fun n=>(e n).2.1) t:=double_tiny cp (fun n=>(p n).2.2.1)
  let α:=fun n=>(e n).2.2

  have l:=((pilots free []).cons b).cons a
  have y (i:Role):Follows free (fun n=>α n i) (θ i):=
    double_tiny cp (fun n=>(p n).2.2.2 i)
  rintro ⟨q,fr⟩
  let Q:=fun n i j t=> i≠j ∧ i≠t ∧ j≠t ∧ i≠q ∧ j≠q ∧ t≠q ∧
    Fissure S J k [(e n).1,(e n).2.1] [α n i,α n j,α n t]
  obtain ⟨i,_,u⟩:=free.some roster (fun n i=>∃j t:Role,Q n i j t)
    (free.all fun n=>by
      obtain ⟨i,v⟩:=(p n).1 q
      exact ⟨i,all_names i,v⟩)
  obtain ⟨j,_,v⟩:=free.some roster (fun n j=>∃t:Role,Q n i j t)
    (free.more u fun n g=>by obtain ⟨j,w⟩:=g;exact ⟨j,all_names j,w⟩)
  obtain ⟨t,_,w⟩:=free.some roster (fun n t=>Q n i j t)
    (free.more v fun n g=>by obtain ⟨t,w⟩:=g;exact ⟨t,all_names t,w⟩)
  obtain ⟨_,ij,it,jt,iq,jq,tq,_⟩:=Ultra.exists_at w
  exact (remains_fissure (roles:=[i,j,t]) cp l y
    (free.more w fun _ g=>g.2.2.2.2.2.2)).bad (fr _ _ _ ij it jt iq jq tq)

theorem eclipses (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K)
    (cp:Supremum K) (g:Listed S J) (k:Nat) : MobileAvoid V₀ (Eclipse S J k):=
  sky_avoid law cg bar cp g fun _ _ _ h=>eclipse_shut cp h

variable {ω:View R} {Q:Nat→View R}
def darkened (S:K→Prop) (J:Nat→List K) (A:Ultra) (w:View R) (k l:Nat) (z:Nat→Quad V₀) :=
  limited A w z l ∧
    ∃ (u v:K) (θ:Role→K) (t:K),Reads A w z u v ∧ Person A R z θ t ∧ Dusk S J k [u,v] θ

variable {ω:View R} {Q:Nat→View R}

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eclipse_fence (l:Germ.Ready R) (hd:0<D) (hb:0<B)
    (good:MobileAvoid V₀ (Eclipse S J k)) (ω:View R) (m:Nat) :
    Fence A R (darkened S J A ω k m):=by
  intro Q q
  have h:=Nat.mul_pos (by decide:0<4) hd
  obtain ⟨M,δ,r,v⟩:=good (4*D*Q) B (Nat.mul_pos h q) hb (m:K)
  refine ⟨fun n=>mobileHit (Eclipse S J k) (ω.M n) (ω.N n) (m:K) δ (R n).x,
    A.tails ⟨M,?_⟩,?_⟩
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
      sub a.thin sh gp a.arena.box (ω.first n) (ω.second n) δ r (Std.le_refl _)
    rw [Nat.mul_assoc (4*D) Q] at ct
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_lt ct) a.dense) h
  rintro z _ ⟨m',u,v,θ,t,j,b,c⟩
  apply A.more (A.both m' (A.both (j.1 δ r) (A.both (j.2 δ r) (A.both
    (b.witnessed .A δ r) (A.both (b.witnessed .B δ r)
      (A.both (b.witnessed .C δ r) (b.witnessed .D δ r)))))))
  exact fun _ g=>⟨g.1.1,g.1.2,u,v,θ,c,g.2⟩

def any_darkened (S:K→Prop) (J:Nat→List K) (A:Ultra) (Q:Nat→View R) (n:Nat) (z:Nat→Quad V₀) :=
  ∃i∈List.range (n+1), ∃k∈List.range (n+1), ∃m∈List.range (n+1),darkened S J A (Q i) k m z

omit [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eclipse_fences (l:Germ.Ready R) (hd:0<D) (hb:0<B)
    (good:∀k,MobileAvoid V₀ (Eclipse S J k)) (Q:Nat→View R) (n:Nat) :
    Fence A R (any_darkened S J A Q n):=
  Fence.finite _ (fun _ _=>Fence.finite _ (fun k _=>Fence.finite _
    (fun _ _=>eclipse_fence l hd hb (good k) _ _)))


def Luster (S:K→Prop) (A:Ultra) (Q:Nat→View R) (z:Nat→Quad V₀) (θ:Role→K) :=
  ∀i x y,Reads A (Q i) z x y→Constellation (Gen S [x,y]) θ

theorem rising (cp:Supremum K) (g:Listed S J) (p:Person A R z₀ θ t)
    (h:∀n,¬any_darkened S J A Q n z₀) : Luster S A Q z₀ θ:=by
  intro i x y r
  obtain ⟨m,a⟩:=r.small cp
  apply Classical.byContradiction
  intro no
  obtain ⟨k,e⟩:=dims cp g no
  exact h (i+m+k) ⟨i,List.mem_range.mpr (by omega), k,List.mem_range.mpr (by omega),
    m,List.mem_range.mpr (by omega),a,x,y,θ,t,r,p,e⟩

end
end Aperture101.Dial

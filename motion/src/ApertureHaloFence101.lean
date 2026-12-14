import ApertureFringe101
/- A countably reusable exceptional-family bound for all requested views of the dual positions. -/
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

structure View (R:Nat→Sheet V₀ K B D) where
  M : Nat→Quad V₀→K
  N : Nat→Quad V₀→K
  first : ∀n, OrderedFieldView (R n).W (R n).Z (M n)
  second : ∀n, OrderedFieldView (R n).W (R n).Z (N n)

def affine (R:Nat→Sheet V₀ K B D) (a b c d e f:Nat→K) : View R :=
  let sh (n:Nat) : Shines (R n).W (R n).x (R n).y (R n).Z :=
    fun _ i=>(R n).all.arena.shines _ ((R n).all.sub.subset i)
  ⟨fun n=>imageOf (R n).Z (a n) (b n) (c n),fun n=>imageOf (R n).Z (d n) (e n) (f n),
    fun n=>affine_view (sh n) _ _ _,fun n=>affine_view (sh n) _ _ _⟩

def Reads (A:Ultra) (w:View R) (z:Nat→Quad V₀) (x y:K) :=
  Follows A (fun n=>w.M n (z n)) x ∧ Follows A (fun n=>w.N n (z n)) y

def limited (A:Ultra) (w:View R) (z:Nat→Quad V₀) (k:Nat) :=
  A.p (fun n=>Box (k:K) (w.M n (z n)) ∧ Box (k:K) (w.N n (z n)))

def exception (S:K→Prop) (J:Nat→List K) (A:Ultra) (w:View R) (k l:Nat) (z:Nat→Quad V₀) :=
  limited A w z l ∧
    ∃ (u v:K) (θ:Role→K) (t:K),Reads A w z u v ∧ Person A R z θ t ∧ Crack S J k [u,v] θ

variable {ω:View R} {Q:Nat→View R}

theorem Reads.small (cp:Supremum K) (h:Reads A ω z₀ x y) :
    ∃k,limited A ω z₀ k:=by
  obtain ⟨i,a⟩:=Sundial.arch cp (x+1)
  obtain ⟨j,b⟩:=Sundial.arch cp (-x+1)
  obtain ⟨k,c⟩:=Sundial.arch cp (y+1)
  obtain ⟨l,d⟩:=Sundial.arch cp (-y+1)
  refine ⟨i+j+k+l,A.more (A.both (h.1 1 (by grind)) (h.2 1 (by grind))) ?_⟩
  intro n g
  have :=(OrderedRing.natCast_nonneg (a:=i):0≤(i:K))
  have :=(OrderedRing.natCast_nonneg (a:=j):0≤(j:K))
  have :=(OrderedRing.natCast_nonneg (a:=k):0≤(k:K))
  have :=(OrderedRing.natCast_nonneg (a:=l):0≤(l:K))
  rw [Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_add]
  unfold Box at *;grind

theorem halo_fence (l:Germ.Ready R) (hd:0<D) (hb:0<B)
    (good:MobileAvoid V₀ (Halo S J k)) (ω:View R) (m:Nat) :
    Fence A R (exception S J A ω k m):=by
  intro Q q
  have h:=Nat.mul_pos (by decide:0<4) hd
  obtain ⟨M,δ,r,v⟩:=good (4*D*Q) B (Nat.mul_pos h q) hb (m:K)
  refine ⟨fun n=>mobileHit (Halo S J k) (ω.M n) (ω.N n) (m:K) δ (R n).x,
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
  have d:Apart θ:=by
    have:=b.left
    have:=b.right
    unfold Apart;grind
  apply A.more (A.both m' (A.both (j.1 δ r) (A.both (j.2 δ r) (A.both
    (b.witnessed .A δ r) (A.both (b.witnessed .B δ r)
      (A.both (b.witnessed .C δ r) (b.witnessed .D δ r)))))))
  exact fun _ g=>⟨g.1.1,g.1.2,u,v,θ,c,d,g.2⟩

def any_exception (S:K→Prop) (J:Nat→List K) (A:Ultra) (Q:Nat→View R) (n:Nat) (z:Nat→Quad V₀) :=
  ∃i∈List.range (n+1), ∃k∈List.range (n+1), ∃m∈List.range (n+1),exception S J A (Q i) k m z

theorem all_fences (l:Germ.Ready R) (hd:0<D) (hb:0<B)
    (good:∀k,MobileAvoid V₀ (Halo S J k)) (Q:Nat→View R) (n:Nat) :
    Fence A R (any_exception S J A Q n):=
  Fence.finite _ (fun _ _=>Fence.finite _ (fun k _=>Fence.finite _
    (fun _ _=>halo_fence l hd hb (good k) _ _)))

def Gleam (S:K→Prop) (A:Ultra) (Q:Nat→View R) (z:Nat→Quad V₀) (θ:Role→K) :=
  ∀i x y,Reads A (Q i) z x y→Bright (Gen S [x,y]) θ

theorem clear (cp:Supremum K) (g:Listed S J) (p:Person A R z₀ θ t)
    (h:∀n,¬any_exception S J A Q n z₀) : Gleam S A Q z₀ θ:=by
  intro i x y r
  obtain ⟨m,d⟩:=r.small cp
  apply Classical.byContradiction
  intro no
  obtain ⟨k,f⟩:=cracking cp g no
  exact h (i+m+k) ⟨i, List.mem_range.mpr (by omega), k,List.mem_range.mpr (by omega),
    m,List.mem_range.mpr (by omega),d,x,y,θ,t,r,p,f⟩

end
end Aperture101.Dial

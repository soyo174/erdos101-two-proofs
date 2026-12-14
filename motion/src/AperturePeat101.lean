import ApertureFeather101
/- An algebraic carrier for the first variations pays its dimension only once per higher order. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

variable {B L M N:List K}

theorem slower (g:L⊆M):Below (Arena S L) (Arena S M):=
  Know.into ((Gen.down (.self _) g).trans (Know.sub _))

theorem transfer (h:L⊆M) (e:D.stable S) (u:∀x∈L,Arena S M (D x))
    (a:Arena S L x):Arena S M (D x):=by
  intro P p
  have q:P.quiet (Gen S L):=p.nest (Gen.down (.self _) h)
  have r:(P.bracket D).quiet (Gen S L):=by
    have g:(P.bracket D).quiet S:=by
      intro z t
      change P (D z)-D (P z)=0
      have j:=p.nest (Gen.sub S M)
      rw [j (e t),j t,D.zero];grind
    apply g.gen
    intro z t
    change P (D z)-D (P z)=0
    rw [u z t P p,q (Gen.has _ t),D.zero];grind
  have g:P (D x)-D (P x)=0:=a _ r
  rw [a _ q,D.zero] at g
  grind

def nodes (D:Pen K) (M:List K):Nat→List K
  | 0=>[]
  | j+1=>M++(nodes D M j).map D.fn

theorem cost (D:Pen K) (M:List K) (n:Nat):(nodes D M n).length=n*M.length:=by
  induction n with
  | zero=>simp [nodes]
  | succ n ih=>simp only [nodes,List.length_append,List.length_map,ih];grind

theorem up (D:Pen K) (M:List K) (n:Nat):nodes D M n⊆nodes D M (n+1):=by
  induction n with
  | zero=>simp [nodes]
  | succ n ih=>
    change M++(nodes D M n).map D.fn⊆M++(nodes D M (n+1)).map D.fn
    exact List.append_subset.mpr ⟨List.subset_append_left _ _,
      (List.map_subset _ ih).trans (List.subset_append_right _ _)⟩

theorem up_long (D:Pen K) (M:List K) (h:k≤m):nodes D M k⊆nodes D M m:=by
  induction h with
  | refl=>exact List.Subset.refl _
  | step _ h=>exact h.trans (up D M _)

def carrier (D:Pen K) (S:K→Prop) (L M:List K):Prop:=
  ∀P:Pen K,P.quiet (Gen S (L++M))→∀z∈L,P (D z)=0

theorem next (h:carrier D S L M) (e:D.stable S) (n:Nat)
    (a:Arena S (L++nodes D M n) x):Arena S (L++nodes D M (n+1)) (D x):=by
  apply transfer _ e _ a
  · exact List.append_subset.mpr ⟨List.subset_append_left _ _,
      (up _ _ _).trans (List.subset_append_right _ _)⟩
  · intro y u
    rcases List.mem_append.mp u with c|c
    · have j:Arena S (L++M) (D y):=fun P p=>h P p _ c
      exact slower (List.append_subset.mpr ⟨List.subset_append_left _ _,
        (List.subset_append_left M _).trans (List.subset_append_right _ _)⟩) j
    rw [nodes]
    exact Arena.has _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem c)))

theorem down (h:carrier D S L M) (e:D.stable S) (u:x∈L) (a:k≤m):
    Arena S (L++nodes D M m) (power D x k):=by
  have g:Arena S (L++nodes D M k) (power D x k):=by
    induction k with
    | zero=>exact Arena.has _ (List.mem_append_left _ u)
    | succ k ih=>
      rw [← power_next]
      exact next h e k (ih (by omega))
  exact slower (List.append_subset.mpr ⟨List.subset_append_left _ _,
    (up_long _ _ a).trans (List.subset_append_right _ _)⟩) g

theorem free_cost (ch:Unramified K) (s:Base S) (f:Free S l)
    (h:∀x∈l,Arena S r x):l.length≤r.length:=
  Sundial.arity f s (Gen.base _ _)
    (finite_gen (Gen.base S r) (fun x e=>Know.dep ch (Gen.base _ _) (h x e)))
    (fun _ e=>Gen.has _ e)

theorem joint_cost (ch:Unramified K) (s:Base S)
    (f:Free S l) (g:Free S r) (w:Whistle S r l)
    (h:∀x∈l,Arena S N x) (u:∀x∈r,Arena S N x):l.length+r.length≤N.length:=by
  obtain ⟨v,p,q,t⟩:=choose (Gen.base S l) r
  have e:r.length≤v.length:=by
    apply free_cost ch s g
    intro x e P a
    obtain ⟨Q,m,b,c⟩:=w P (a.nest (Gen.sub _ _))
    rw [← b _ e]
    have o:Q.quiet (Gen S l):=m.gen c
    have y:Q.quiet (Gen (Gen S l) v):=o.gen (fun _ z=>(b _ (p z)).trans (a (Gen.has _ z)))
    exact y.dep ch (Gen.base _ _) (t _ e)
  have a:(l++v).length≤N.length:=by
    apply free_cost ch s (joint s f q)
    intro x j
    exact (List.mem_append.mp j).elim (h x) (fun z=>u _ (p z))
  rw [List.length_append] at a
  omega

theorem stepcost (h:carrier D S L M) (e:D.stable S) (j:x∈L) (u:y∈L) (g:k≤m):
    ∀z∈steps D x y k,Arena S (L++nodes D M m) z:=by
  intro z a
  rcases List.mem_append.mp a with r|r
  · obtain ⟨v,t,rfl⟩:=List.mem_map.mp r
    exact down h e j (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp t)) g)
  obtain ⟨v,t,rfl⟩:=List.mem_map.mp r
  exact down h e u (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp t)) g)

theorem four_cost (ch:Unramified K) (s:Base S) (e:D.stable S) (h:carrier D S L M)
    (j:x∈L) (u:y∈L) (a:z∈L) (b:w∈L)
    (f:Free S (steps D x y k)) (g:Free S (steps D z w k))
    (r:Whistle S (steps D z w k) (steps D x y k)):
    4*k≤L.length+k*M.length:=by
  have q:=joint_cost ch s f g r (stepcost h e j u (Nat.le_refl k))
    (stepcost h e a b (Nat.le_refl k))
  simp only [steps,List.length_append,List.length_map,List.length_range,cost] at q
  omega

end Pendulum

end
end Aperture101.Motion

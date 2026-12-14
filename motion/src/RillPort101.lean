import RillTight101
namespace Array101.Rill
open Array101.Sail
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

theorem gap_all (g:Gap dots t x) (ne:i≠o):wide t (name i) (name o) x:=by
  intro e h f j
  have a:=g _ h _ j
  have b:=g _ j _ h
  have r:=g _ j _ j
  simp only [dots] at *
  cases i <;> cases o <;> simp only [name] <;> grind

theorem complete_roles (k:Nat) (r:Role):∃q,spinRole k q=r:=by
  induction k generalizing r with
  | zero=>exact ⟨_,rfl⟩
  | succ k ih=>
    obtain ⟨u,g⟩:∃u,go u=r:=by
      cases r
      · exact ⟨.D,rfl⟩
      · exact ⟨.A,rfl⟩
      · exact ⟨.B,rfl⟩
      · exact ⟨.C,rfl⟩
    obtain ⟨q,p⟩:=ih u
    exact ⟨q,by rw [spinRole,p,g]⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pack (r:Raw s t x y w R)
    (h:∀i:Role,(bank t (pick k i)).length≤M):
    ∃z:List V,Raw z t x y w R ∧ z.length≤4*M:=by
  have b (i:Role):(bank t (name i)).length≤M:=by
    obtain ⟨q,rfl⟩:=complete_roles k i
    exact h q
  obtain ⟨z,_,r,l⟩:=r.compress
  refine ⟨z,r,Nat.le_trans l ?_⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (b .A) (b .B))
    (b .C)) (b .D)) (Nat.le_of_eq (by omega))

theorem consistent (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (ne:i≠o) (R:K) (d:Nat) :
    ∃n:Nat,∀{t:List (Quad V)} {x:V→K} {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
    Tide A R d t x X Y W → FixedPair i o t x → t.length≤n:=by
  obtain ⟨n,ε,u,v⟩:=Band.separated law bar cp ne R d
  refine ⟨n^2,?_⟩
  intro t x A X Y W h k
  apply Nat.le_of_not_lt
  intro b
  have z:A.p (fun m=>Cluster i o t (X m) ε):=by
    refine every t (fun m e=>∀f∈t, Box ε (X m (name i e)-X m (name i f)) ∧
      Box ε (X m (name o e)-X m (name o f))) ?_
    intro e he
    refine every t (fun m f=>Box ε (X m (name i e)-X m (name i f)) ∧
      Box ε (X m (name o e)-X m (name o f))) ?_
    intro f hf
    obtain ⟨a,j⟩:=k _ he _ hf
    have p:=(h.axis _ he i).sub (h.axis _ hf i)
    have q:=(h.axis _ he o).sub (h.axis _ hf o)
    rw [a] at p
    rw [j] at q
    refine A.more (A.both (p _ u) (q _ u)) ?_
    intro m g
    unfold Box at *
    grind
  obtain ⟨m,c,s,r,f,l⟩:=h.show_at (Nat.le_of_lt b) z
  exact v l f r c

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slim (h:Tide A R J t x X Y W) (z:l.Sublist t)
    (y:∀i:Role,(bank l (pick k i)).length≤M)
    (s:(4*M)^2≤d*l.length) : Tide A R d l x X Y W:=by
  refine ⟨fun _ f=>h.axis _ (z.subset f),A.more h.real ?_⟩
  rintro n ⟨_,r,_⟩
  obtain ⟨u,g,p⟩:=pack (r.restrict z) y
  exact ⟨u,g,Nat.le_trans (Nat.pow_le_pow_left p _) s⟩

end
end Array101.Rill
#print axioms Array101.Rill.consistent
#print axioms Array101.Rill.slim

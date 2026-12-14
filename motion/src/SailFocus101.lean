import SailBan101
namespace Array101.Sail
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
open Array101.Abel.Palette
variable {F:Abel.Palette.Task K} {G:Type} [IntModule G] {f g h:K→G}

def blur (F:Abel.Palette.Task K) : Signal K :=
  fun n a b c d _ => ∃η:K,0<η ∧ η≤tiny K n ∧ F η a b c d

theorem surge (no:¬Avoid V F) :
    ∃D B:Nat,Flow V (B:K) D (blur F) := by
  apply Classical.byContradiction
  intro h
  apply no
  intro D B _ _
  apply Classical.byContradiction
  intro bad
  apply h
  refine ⟨D,B,?_⟩
  intro N l
  apply Classical.byContradiction
  intro e
  refine bad ⟨N,tiny K l,tiny_pos K l,?_⟩
  intro s t x y Z size gr ht sh gp bx ξ xp xx
  apply Nat.lt_of_not_ge
  intro g
  let T:=Hol.select t (holds F ξ x)
  have sub:T.Sublist t:=List.filter_sublist
  have sample:Raw s t x y Z (B:K):=⟨gr,ht,sh,gp,bx⟩
  exact e ⟨⟨s,T,x,y,Z⟩,sample.restrict sub,
    fun _ he=>⟨ξ,xp,xx,(select_in he).2⟩,size,by change s.length^2≤_;rw [Nat.pow_two];exact g⟩

theorem centre (cp:Supremum K)
    (p:free.p (fun n=>shinesOn (blur F) n (X n) (W n) e))
    (q:∀i:Role,Follows free (fun n=>X n (name i e)) (x (name i e))) :
    Focus F (x e.a) (x e.b) (x e.c) (x e.d) := by
  intro ε ep
  obtain ⟨n,⟨δ,dp,ds,hm⟩,l,h1,h2,h3,h4⟩:=Ultra.exists_at (free.both p
    (free.both (tiny_follows cp ε ep)
      (free.both (q .A ε ep) (free.both (q .B ε ep) (free.both (q .C ε ep) (q .D ε ep))))))
  exact ⟨δ,dp,by unfold Box at l;grind,_,_,_,_,hm,h1,h2,h3,h4⟩

/-- Four angles may be cyclically re-indexed. Only the first three
must admit additive coordinates; recovery involving the fourth is unnecessary. -/
structure Triangle (F:Abel.Palette.Task K) (k:Nat) (f g h:K→G) : Prop where
  row : ∀u:Role→K,Focus F (u .A) (u .B) (u .C) (u .D) →
    f (u (spinRole k .A))+g (u (spinRole k .B))=h (u (spinRole k .C))
  one : ∀u v:Role→K,Focus F (u .A) (u .B) (u .C) (u .D) →
    Focus F (v .A) (v .B) (v .C) (v .D) →
    f (u (spinRole k .A))=f (v (spinRole k .A)) → u (spinRole k .A)=v (spinRole k .A)
  two : ∀u v:Role→K,Focus F (u .A) (u .B) (u .C) (u .D) →
    Focus F (v .A) (v .B) (v .C) (v .D) →
    g (u (spinRole k .B))=g (v (spinRole k .B)) → u (spinRole k .B)=v (spinRole k .B)
  three : ∀u v:Role→K,Focus F (u .A) (u .B) (u .C) (u .D) →
    Focus F (v .A) (v .B) (v .C) (v .D) →
    h (u (spinRole k .C))=h (v (spinRole k .C)) → u (spinRole k .C)=v (spinRole k .C)

theorem Triangle.avoid (q:Triangle F k f g h)
    (cg:Cages V K) (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K) : Avoid V F := by
  apply Classical.byContradiction
  intro no
  obtain ⟨D,B,flow⟩:=surge no
  refine dry cg law bar cp k ?_ flow
  intro t X W p x r
  let c := fun (e:Quad V) i=>x (name i e)
  have o:=fun e he => centre cp (p e he) (r _ he)
  refine ⟨G,‹IntModule G›,f∘x,g∘x,h∘x,?_⟩
  exact ⟨fun _ i=>q.row (c _) (o _ i),
    fun e i u j=>⟨q.one (c e) (c u) (o e i) (o u j),congrArg f⟩,
    fun e i u j=>⟨q.two (c e) (c u) (o e i) (o u j),congrArg g⟩,
    fun e i u j=>⟨q.three (c e) (c u) (o e i) (o u j),congrArg h⟩⟩

end
end Array101.Sail
#print axioms Array101.Sail.Triangle.avoid
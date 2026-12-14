import MeadowRidge101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Aperture101.Sundial
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {A:Ultra} {s U V' W:Nat→K} {α β γ δ ε a' c' : K}

variable {C:Plate I J K b d} {p:Tile I J K} {Z:Tile I J K→K} {X:Nat→Tile I J K}


omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem near_tile (x:∀i,Follows A (fun n=>(X n).1 i) (p.1 i))
    (y:∀j,Follows A (fun n=>(X n).2 j) (p.2 j)): Near A C p X:=by
  intro z w
  rcases C.each w with ⟨j,rfl⟩|⟨i,rfl⟩
  · exact y j
  exact x i

theorem interval (l:Follows A U a) (m:A.p (fun n=>Interval α β (U n))):Interval α β a:=
  ⟨compare_limit (Follows.fixed A _) l (A.more m fun _ p=>p.1),
   compare_limit l (Follows.fixed A _) (A.more m fun _ p=>p.2)⟩

theorem box_limit (C:Plate I J K b d) (cp:Supremum K) (r:K)
    (h:∀z∈C.all,A.p (fun n=>Interval (-r) r (z (X n)))):
    ∃p:Tile I J K, Near A C p X:=by
  obtain ⟨x,w⟩:=Classical.axiomOfChoice (fun i=>clamp cp (h _ (C.xmem i)))
  obtain ⟨y,v⟩:=Classical.axiomOfChoice (fun j=>clamp cp (h _ (C.ymem j)))
  exact ⟨(x,y),near_tile (fun i=>(w i).2) (fun j=>(v j).2)⟩

def Chamber (C:Plate I J K b d) (r:K) (l:List (Tile I J K→K)) (p:Tile I J K):Prop:=
  (∀x∈C.all,Interval (-r) r (x p)) ∧ (∀j,C.eqn j p=0) ∧ (∀f∈l,0≤f p)

def Habitat (C:Plate I J K b d) (r:K) (l:List (Tile I J K→K)) (p:Tile I J K):Prop:=
  (∀x∈C.all,Interior (-r) r (x p)) ∧ C.Right p ∧ (∀f∈l,0<f p)

def Formed (C:Plate I J K b d) (l:List (Tile I J K→K)):Prop:=∀f∈l,∃n,Crop C.all n f

variable {r₀:K} {l:List (Tile I J K→K)}
omit [Std.IsLinearOrder K] [OrderedRing K] in
theorem Habitat.chamber (h:Habitat C r₀ l p):Chamber C r₀ l p:=
  ⟨fun _ e=>⟨Std.le_of_lt (h.1 _ e).1,Std.le_of_lt (h.1 _ e).2⟩,
   fun j=>(h.2.1 j).1,fun _ e=>Std.le_of_lt (h.2.2 _ e)⟩

theorem chamber_limit (cp:Supremum K) (b:Formed C l) (h:A.p (fun n=>Chamber C r₀ l (X n))):
    ∃p:Tile I J K, Chamber C r₀ l p ∧ Near A C p X:=by
  obtain ⟨p,w⟩:=box_limit C cp r₀ (X:=X) (A:=A) (fun z e=>A.more h fun n m=>m.1 _ e)
  refine ⟨p,⟨fun x e=>interval (w _ e) (A.more h fun _ m=>m.1 _ e),?_,?_⟩,w⟩
  · intro j
    have z:=(C.eqn_crop j).limit w
    have u:=A.more h fun _ m=>m.2.1 j
    exact Std.le_antisymm (compare_limit z (Follows.fixed A 0) (A.more u fun _ m=>by grind))
      (compare_limit (Follows.fixed A 0) z (A.more u fun _ m=>by grind))
  intro f u
  obtain ⟨_,c⟩:=b f u
  exact compare_limit (Follows.fixed A 0) (c.limit w) (A.more h fun _ m=>m.2.2 _ u)

theorem Habitat.fresh (u:Habitat C r₀ l p) (b:Formed C l) (q:Near A C p X)
    (e:A.p (fun n=>∀j,C.eqn j (X n)=0)):A.p (fun n=>Chamber C r₀ l (X n)):=by
  have w:=at_once A C.all (fun x n=>Interior (-r₀) r₀ (x (X n)))
    (fun x a=>lives (q _ a) (u.1 _ a))
  have v:=at_once A l (fun f n=>0<f (X n)) (fun f a=>by
    obtain ⟨_,h⟩:=b _ a
    exact compare_steps (Follows.fixed A 0) (h.limit q) (u.2.2 _ a))
  exact A.more (A.both w (A.both e v)) fun i a=>
    ⟨fun x m=>⟨Std.le_of_lt (a.1 _ m).1,Std.le_of_lt (a.1 _ m).2⟩,
      a.2.1,fun _ m=>Std.le_of_lt (a.2.2 _ m)⟩

theorem peak (A:Ultra) (cp:Supremum K) (b:Formed C l) (u:Chamber C r₀ l p) (h:Crop C.all n Z):
    ∃q,Chamber C r₀ l q ∧ ∀t,Chamber C r₀ l t→Z t≤Z q:=by
  have bound:∃w:K,∀z,Chamber C r₀ l z→Z z≤w:=by
    apply Classical.byContradiction
    intro no
    have bad (n:Nat) : ∃t,Chamber C r₀ l t ∧ (n:K)<Z t:=by
      apply Classical.byContradiction
      intro e
      exact no ⟨n,fun t m=>by have g:¬(n:K)<Z t:=fun h=>e ⟨t,m,h⟩;grind⟩
    obtain ⟨x,e⟩:=Classical.axiomOfChoice bad
    obtain ⟨t,_,v⟩:=chamber_limit cp b (X:=x) (A.all fun n=>(e n).1)
    obtain ⟨j,a,c⟩:=Ultra.exists_at (A.both (grows A cp (Z t+1))
      (h.limit v 1 OrderedRing.zero_lt_one))
    have g:=(e j).2
    unfold Box at c
    grind
  let P:=fun y=>∃x,Chamber C r₀ l x ∧ Z x=y
  obtain ⟨w,k⟩:=bound
  obtain ⟨s,t,e⟩:=cp P ⟨_,p,u,rfl⟩ ⟨w,by rintro _ ⟨x,q,rfl⟩;exact k _ q⟩
  have pick (n:Nat) : ∃x,Chamber C r₀ l x ∧ s-tiny K n<Z x:=by
    apply Classical.byContradiction
    intro no
    have q:=e (s-tiny K n) (by
      rintro _ ⟨x,v,rfl⟩
      have : ¬s-tiny K n<Z x:=fun a=>no ⟨_,v,a⟩
      grind)
    have :=tiny_pos K n
    grind
  obtain ⟨x,m⟩:=Classical.axiomOfChoice pick
  obtain ⟨z,j,a⟩:=chamber_limit cp b (X:=x) (A.all fun n=>(m n).1)
  have h₀:=compare_limit ((Follows.fixed A s).sub (tiny_follows cp)) (h.limit a)
    (A.all fun n=>Std.le_of_lt (m n).2)
  exact ⟨z,j,fun t₀ u=>Std.le_trans (t _ ⟨_,u,rfl⟩) (by grind)⟩

end
end Array101.Meadow
#print axioms Array101.Meadow.peak
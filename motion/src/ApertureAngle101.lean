import ApertureMovement101
/- The angular projection of each role is atomless, uniformly over centers depending on the chart. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

variable {Q:Nat} {o:Role}

def lone (o:Role) (δ:K) : Signal K := fun n a b c d _ =>
  Box (tiny K n) ((match o with
    | .A=>a
    | .B=>b
    | .C=>c
    | .D=>d)-δ)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shine_lone:shinesOn (lone o δ) n g w' e' ↔ Box (tiny K n) (g (name o e')-δ):=by
  cases o <;> rfl

theorem not_lone (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K) (D:Nat) (o:Role) (δ:K) : ¬Flow V R D (lone o δ):=by
  intro h
  obtain ⟨B,q⟩:=Sundial.arch cp R
  have m:R<((B+1:Nat):K):=by rw [Semiring.natCast_succ];grind
  have j:Flow V ((B+1:Nat):K) D (lone o δ):=by
    intro n i
    obtain ⟨b,r,s,u,v⟩:=h n i
    refine ⟨b,⟨r.gr,r.th,r.sh,r.gp,?_⟩,s,u,v⟩
    intro z t
    have e:=r.bx z t
    unfold Box at *
    grind
  have r:∃k:Nat,spinRole k .D=o:=by
    cases o
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
  obtain ⟨k,rfl⟩:=r
  exact not_inclined (δ:=δ) (k:=k) law cg bar cp (Nat.succ_pos B) j (fun _ _ _ _ n=>shine_lone.mp n)

def ManyAt (V:Type) (R:K) (o:Role) (D N:Nat) (ε δ:K):=
  ∃d:Snapshot V K,Raw d.s d.t d.x d.y d.z R ∧
    (∀e∈d.t,Box ε (d.x (name o e)-δ)) ∧ N≤d.s.length ∧ d.s.length^2≤D*d.t.length

def AvoidOne (V:Type) (R:K) (o:Role) (D:Nat):=
  ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    N≤s.length→Raw s t x y w R→∀δ:K,D*count t (fun e=>Box ε (x (name o e)-δ))<s.length^2

theorem crowded_one (h:¬AvoidOne V R o D) (N:Nat) (ε:K) (p:0<ε):
    ∃u:K,Box R u ∧ ManyAt V R o D N ε u:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,ap,eq⟩:=scale_down (w:=(2:K)) (by grind) p
  refine h ⟨N+1,Nat.succ_pos _,a,ap,?_⟩
  intro s t x y w n r d
  apply Nat.lt_of_not_ge
  intro u
  let F:=fun e=>Box a (x (name o e)-d)
  let l:=Array101.Hol.select t F
  have sub:l.Sublist t:=List.filter_sublist
  have m:s.length^2≤D*l.length:=u
  have pp:0<l.length:=Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) m)
  obtain ⟨e,t₀⟩:=List.exists_mem_of_length_pos pp
  have e₀:name o e∈s:=by
    obtain ⟨A,B,C,D⟩:=r.gr.g.vertices e (sub.subset t₀)
    cases o
    · exact A
    · exact B
    · exact C
    · exact D
  refine no ⟨x (name o e),r.bx _ e₀,⟨s,l,x,y,w⟩,r.restrict sub,?_,Nat.le_of_succ_le n,m⟩
  intro f t₁
  have j:F f:=(select_in t₁).2
  have k:F e:=(select_in t₀).2
  change Box ε (x (name o f)-x (name o e))
  unfold F Box at *
  grind

theorem avoid_one (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D:Nat) (o:Role):AvoidOne V R o D:=by
  apply Classical.byContradiction
  intro no
  have h:=fun i:Nat=>crowded_one no i _ (tiny_pos K i)
  let a:=fun i=>(h i).choose
  have y (i:Nat) : Box R (a i) ∧ ManyAt V R o D i (tiny K i) (a i):=(h i).choose_spec
  obtain ⟨δ,lim⟩:=Germ.bounded (x:=a) cp (free.all fun n=>(y n).1)
  apply not_lone law cg bar cp R D o δ
  intro n j
  obtain ⟨ε,ep,eq⟩:=scale_down (w:=(2:K)) (by grind) (tiny_pos K j)
  obtain ⟨i,m,x,z⟩:=Ultra.exists_at (free.both (show free.p (fun i=>n≤i) from
    free.tails ⟨n,fun _ h=>h⟩) (free.both (tiny_follows cp ε ep) (lim ε ep)))
  obtain ⟨d,p,q,g,t⟩:=(y i).2
  refine ⟨d,p,?_,Nat.le_trans m g,t⟩
  intro e u
  apply shine_lone.mpr
  have w:=q e u
  unfold Box at *
  grind

theorem solo_rare (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D Q:Nat) (o:Role):
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      N≤s.length→s.length^2≤D*t.length→Raw s t x y w R→
      ∀v:K,Q*count t (fun e=>Box ε (x (name o e)-v))<t.length:=by
  obtain ⟨n,np,ε,p,m⟩:=avoid_one law cg bar cp R (D*Q) o
  refine ⟨n,np,ε,p,?_⟩
  intro s t x y w n d r v
  have z:=Nat.lt_of_lt_of_le (m n r v) d
  rw [Nat.mul_assoc] at z
  exact Nat.lt_of_mul_lt_mul_left z

end
end Aperture101.Motion

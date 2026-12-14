import ApertureSparks101
/- Finite scalar equations of projectively normalized height, with no varying-coefficient limit loss. -/
namespace Aperture101.Glint
open Lean.Grind Classical Germ Meridian Dial Day
open CapVal101 CapViewAD101 Array101.Hol Array101.OrderCut
open CapAD101 (Quad)
open Net (dots Shines)
open Array101.Hol.Physical (Cages Barrier)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {A : Ultra}
variable {s u : List V} {t v : List (Quad V)} {x y a b : V → K} {Z z w : Quad V → K×K}
  {X Y : Nat → V → K} {W : Nat → Quad V → K×K}
  {R ε : K} {k D B I J m n : Nat} {i j : Role} {f : V→V}
variable {H:Signal K} {T:K} {U:K×K→K} {q:Quad V→V}
open Array101.Hol.Physical (ordinal before)

open Net (part mem cell)
open Array101.Hol.Local
variable {P:Quad V→Prop} {L L₁ L₂:List (Quad V→Prop)} {h r Q:Nat}
  {M:Nat→Quad V→K} {O:Quad V→K}

open Sundial Trace Drift
variable {p c a₀ b₀ δ:K} {f₀ g₀:K→K} {u₀ v₀:Nat→K}
    {F G:Nat→Nat→K} {j₀:Nat}

def stripe (d:Nat) (c:Nat→K) (z:K): K:=
  match d with
  | 0=>0
  | m+1=>c 0 + stripe m (fun i=>c (i+1)) z * z

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stripe_zero (p:∀i<k,u₀ i=0) :
    ∀z:K,stripe k u₀ z=0:=by
  induction k generalizing u₀ with
  | zero=>intro;rw [stripe]
  | succ k ih=>
    intro z
    rw [stripe, p _ (by omega),ih (u₀:=fun i=>u₀ (i+1)) (fun _ i=>p _ (by omega))]
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem stencil (p:∃i<k,u₀ i≠0) :
    ∃c:K,c≠0 ∧ ∃l:List K,l.length<k ∧ ∀z:K,stripe k u₀ z=c*monic l z:=by
  induction k generalizing u₀ with
  | zero =>obtain ⟨_,m,_⟩:=p;omega
  | succ k ih=>
    by_cases r:∃i<k,u₀ (i+1)≠0
    · obtain ⟨a,q,l,h,e⟩:=ih (u₀:=fun i=>u₀ (i+1)) r
      refine ⟨a,q,(0-u₀ 0*a⁻¹)::l,by rw [List.length_cons];omega,?_⟩
      intro z
      rw [stripe,e,monic]
      have:=Field.mul_inv_cancel q
      grind
    have h:∀i<k,u₀ (i+1)=0:=by
      intro i j
      exact Classical.byContradiction (fun e=>r ⟨i,j,e⟩)
    have p₀:u₀ 0≠0:=by
      obtain ⟨i,j,m⟩:=p
      cases i with
      | zero=>exact m
      | succ i=>exact (m (h i (by omega))).elim
    refine ⟨u₀ 0,p₀,[],by simp,?_⟩
    intro z;rw [stripe,stripe_zero (u₀:=fun i=>u₀ (i+1)) h,monic];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem few_roots (p:∃i<k,u₀ i≠0) :
    ∃l:List K,l.length≤k ∧ ∀z:K,stripe k u₀ z=0→z∈l:=by
  obtain ⟨a,q,l,h,e⟩:=stencil p
  obtain ⟨r,j,s⟩:=root_list l
  exact ⟨r,by omega,fun z m=>s _ (by rw [e] at m;grind)⟩

theorem sum_limit (a:Follows A u₀ a₀) (b:Follows A v₀ b₀):
    Follows A (fun n=>u₀ n+v₀ n) (a₀+b₀):=by
  have t:=a.sub ((Follows.fixed A 0).sub b)
  rw [show a₀-(0-b₀)=a₀+b₀ by grind,
    show (fun n=>u₀ n-(0-v₀ n))=(fun n=>u₀ n+v₀ n) by funext;grind] at t
  exact t

theorem stripe_limit (g:∀i<k,Follows A (fun n=>F n i) (u₀ i))
    (f:Follows A v₀ a₀):
    Follows A (fun n=>stripe k (F n) (v₀ n)) (stripe k u₀ a₀):=by
  induction k generalizing F u₀ with
  | zero=>simp only [stripe];exact Follows.fixed A 0
  | succ k ih=>
    simp only [stripe]
    apply sum_limit (g 0 (by omega))
    exact (ih (F:=fun n i=>F n (i+1)) (u₀:=fun i=>u₀ (i+1))
      (fun _ j=>g _ (by omega))).prod f

def Normed (k:Nat) (u:Nat→K) := (∀i<k,Box (1:K) (u i)) ∧ ∃i<k,u i=1

theorem anchored (cp:Supremum K) (g:∀n,Normed k (F n)) :
    ∃u₀:Nat→K, Normed k u₀ ∧ ∀i<k,Follows free (fun n=>F n i) (u₀ i):=by
  have w(i:Nat) : ∃c:K,i<k→Follows free (fun n=>F n i) c:=by
    by_cases a:i<k
    · obtain ⟨c,h⟩:=Germ.bounded cp (free.all (fun n=>(g n).1 i a))
      exact ⟨c,fun _=>h⟩
    exact ⟨0,fun b=>(a b).elim⟩
  let v:=fun i=>(w i).choose
  have p:∀i<k,Follows free (fun n=>F n i) (v i):=fun i=>(w i).choose_spec
  refine ⟨v,⟨fun i m=>sealed (p i m) (free.all fun n=>(g n).1 i m),?_⟩,p⟩
  obtain ⟨i,m,y⟩:=free.some (List.range k) (fun n i=>F n i=1)
    (free.all (fun n=>by simpa using (g n).2))
  exact ⟨i,List.mem_range.mp m,same_limit (p _ (List.mem_range.mp m))
    (Follows.fixed _ 1) ((agree_iff free _ _).mpr y)⟩

def CloseRoots (k:Nat) (R ε δ:K) (u:Nat→K) (l:List K):=
  ∀v:Nat→K,∀t:K, (∀i<k,Box δ (v i-u i)) → Box R t → Box δ (stripe k v t) →
    ∃a∈l,Box ε (t-a)

theorem nearby (cp:Supremum K) (a:Follows free u₀ a₀)
    (f:∀n,Box (tiny K n) (v₀ n-u₀ n)): Follows free v₀ a₀:= by
  intro ε pos
  obtain ⟨δ,e,s⟩:=scale_down (w:=(2:K)) (by grind) pos
  apply free.more (free.both (a δ e) (tiny_follows cp δ e))
  intro n p
  have := f n
  unfold Box at *
  grind

theorem sieve (cp:Supremum K) (k:Nat) (R:K) (h:0<ε) :
    ∃δ:K,0<δ ∧ ∀u:Nat→K,Normed k u→∃l:List K,l.length≤k ∧ CloseRoots k R ε δ u l:=by
  apply Classical.byContradiction
  intro no
  have p (n:Nat) : ∃u:Nat→K,Normed k u ∧
      ∀l:List K,l.length≤k → ¬CloseRoots k R ε (tiny K n) u l:=by
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨_,tiny_pos K n,?_⟩
    intro u r
    exact Classical.byContradiction fun wrong=>bad ⟨u,r,fun _ i m=>wrong ⟨_,i,m⟩⟩
  let F:=fun n=>(p n).choose
  obtain ⟨u,r,o⟩:=anchored (F:=F) cp (fun n=>(p n).choose_spec.1)
  obtain ⟨i,g,b⟩:=r.2
  obtain ⟨l,e,d⟩:=few_roots (u₀:=u) ⟨i,g,by grind⟩
  have t (n:Nat) : ∃q:(Nat→K)×K, (∀i<k,Box (tiny K n) (q.1 i-F n i)) ∧ Box R q.2 ∧
      Box (tiny K n) (stripe k q.1 q.2) ∧ ¬∃a∈l,Box ε (q.2-a):=by
    apply Classical.byContradiction
    intro bad
    exact (p n).choose_spec.2 l e (fun v z a b c=>
      Classical.byContradiction fun r=>bad ⟨(v,z),a,b,c,r⟩)
  let v:=fun n=>(t n).choose.1
  let z:=fun n=>(t n).choose.2
  obtain ⟨c,zc⟩:=Germ.bounded (x:=z) cp (free.all (fun n=>(t n).choose_spec.2.1))
  have q:=stripe_limit (F:=v) (u₀:=u)
    (fun i j=>nearby cp (o i j) (fun n=>(t n).choose_spec.1 i j)) zc
  have y:=nearby (v₀:=fun n=>stripe k (v n) (z n)) cp (Follows.fixed free 0)
    (fun n=>by rw [show stripe k (v n) (z n)-0=stripe k (v n) (z n) by grind];exact (t n).choose_spec.2.2.1)
  have mem:=d _ (same_limit q y rfl)
  obtain ⟨n,g⟩:=Ultra.exists_at (zc ε h)
  exact (t n).choose_spec.2.2.2 ⟨c,mem,g⟩

end
end Aperture101.Glint

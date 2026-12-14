import ApertureTrellis101
/- No exact limiting table has a single nonzero polynomial on each triple of angles. -/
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

variable {e e':Quad V} {g:Quad V→K} {L':V→Nat→K} {d d':Nat}

variable {q':Quad V→V} {P₂:K→K→K} {p₀:K×K}
    {L₀ L₁':V→List (K×K)} {ℓ:List (K×K)}

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

variable {M₀:Index3→K} {C₀:Nat→Index3→K}

def Wall (k:Nat) (M:Index3→K):Palette.Task K:=
  fun ε a b c d=>∃ (R:Index3→K) (θ:Role→K),
    (∀i∈sectors k,Box ε (R i-M i)) ∧
    (∀p:Role,Box ε (surface k R θ p)) ∧ Box ε (a-θ .A) ∧ Box ε (b-θ .B) ∧
      Box ε (c-θ .C) ∧ Box ε (d-θ .D)

def veil (k:Nat) (M:Index3→K) (θ:Role→K) (δ:K) (r:Index3→K) (v:Role→K) :=
  (∀i∈sectors k,Box (δ+δ) (r i-M i)) ∧
  (∀p:Role,Box (δ+δ) (surface k r v p)) ∧ ∀p:Role, Box (δ+δ) (v p-θ p)

theorem glimpse (g:Focus (Wall k M₀) (θ .A) (θ .B) (θ .C) (θ .D)) (u:0<δ):
    ∃w:(Index3→K)×(Role→K),veil k M₀ θ δ w.1 w.2:=by
  obtain ⟨ε,h,e,a,b,c,d,⟨r,v,c₀,z,y₁,y₂,y₃,y₄⟩,x₁,x₂,x₃,x₄⟩:=g δ u
  refine ⟨(r,v),?_,?_,?_⟩
  · intro i q
    have E:=c₀ i q
    change Box _ (r i-M₀ i);unfold Box at E ⊢;grind
  · intro p
    have E:=z p
    change Box _ (surface k r v p);unfold Box at E ⊢;grind
  intro p
  change Box _ (v p-θ p)
  cases p
  · unfold Box at x₁ y₁ ⊢;grind
  · unfold Box at x₂ y₂ ⊢;grind
  · unfold Box at x₃ y₃ ⊢;grind
  · unfold Box at x₄ y₄ ⊢;grind

theorem from_glimpse (cp:Supremum K)
    (g:Focus (Wall k M₀) (θ .A) (θ .B) (θ .C) (θ .D)):
    ∀p:Role,surface k M₀ θ p=0:=by
  obtain ⟨w,m⟩:=Classical.axiomOfChoice (fun n=>glimpse g (tiny_pos K n))
  have u:∀i∈sectors k,Follows free (fun n=>(w n).1 i) (M₀ i):=
    fun i b=>double_tiny cp fun n=>(m n).1 i b
  have v:∀p:Role,Follows free (fun n=>(w n).2 p) (θ p):=
    fun p=>double_tiny cp fun n=>(m n).2.2 p
  intro p
  have f:=surface_limit (Y:=fun n=>(w n).1) (α:=fun n=>(w n).2) u v p
  have e:Follows free (fun n=>surface k (w n).1 (w n).2 p) 0:=by
    apply double_tiny cp
    intro n
    rw [show surface k (w n).1 (w n).2 p-0=surface k (w n).1 (w n).2 p by grind]
    exact (m n).2.1 p
  exact same_limit f e rfl

theorem wall_empty (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (m:Manifest k M₀) :
    EmptyCore V (Wall k M₀):=by
  apply Classical.byContradiction
  intro bad
  obtain ⟨S,L,b,w,_,_,q⟩:=host_deck cp 0 0 (fun _=>(sectors k).map M₀)
  obtain ⟨θ,g,l⟩:=star_focus law cg bar cp b w bad
  exact sky_no b l (fun _ h=> q 0 _ (List.mem_map_of_mem h)) m (from_glimpse cp g)

theorem compact_coeff (cp:Supremum K) (g:∀n,Manifest k (C₀ n)) :
    ∃M:Index3→K,Manifest k M ∧ ∀i∈sectors k,Follows free (fun n=>C₀ n i) (M i):=by
  have w(i:Index3):∃c:K,i∈sectors k→Follows free (fun n=>C₀ n i) c:=by
    by_cases a:i∈sectors k
    · obtain ⟨c,h⟩:=Germ.bounded cp (free.all (fun n=>(g n).1 i a))
      exact ⟨c,fun _=>h⟩
    exact ⟨0,fun b=>(a b).elim⟩
  let v:=fun i=>(w i).choose
  have p:∀i∈sectors k,Follows free (fun n=>C₀ n i) (v i):=fun i=>(w i).choose_spec
  refine ⟨v,⟨fun i m=>sealed (p _ m) (free.all fun n=>(g n).1 i m),?_⟩,p⟩
  intro z
  obtain ⟨i,m,y⟩:=free.some (cube k) (fun n i=>C₀ n (z,i)=1)
    (free.all (fun n=>(g n).2 z))
  exact ⟨i,m,same_limit (p (z,i) (in_sector.mpr m)) (Follows.fixed _ 1) ((agree_iff free _ _).mpr y)⟩

def clearance (V:Type) (D B m k:Nat) (δ:K) (M:Index3→K):=
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {Z:Quad V→K×K},
    Raw s t x y Z (B:K) → m≤s.length → s.length^2≤D*t.length →
    (∀e∈t,holds (Wall k M) δ x e) → False

theorem wall_uniform (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (d:0<D) (b:0<B) (k:Nat):
    ∃m:Nat,∃δ:K,0<δ ∧ ∀M:Index3→K,Manifest k M→clearance V D B m k δ M:=by
  apply Classical.byContradiction
  intro no
  have bad (n:Nat):∃M:Index3→K,Manifest k M ∧ ¬clearance V D B n k (tiny K n) M:=by
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨n,tiny K n,tiny_pos K n,?_⟩
    intro M g
    apply Classical.byContradiction
    intro h
    exact fail ⟨M,g,h⟩
  obtain ⟨M,p⟩:=Classical.axiomOfChoice bad
  obtain ⟨L,m,q⟩:=compact_coeff (C₀:=M) cp (fun n=>(p n).1)
  obtain ⟨n,δ,y,f⟩:=wall_empty law cg bar cp m D B d b
  obtain ⟨η,g,e⟩:=scale_down (w:=(2:K)) (by grind) y
  have high:free.p (fun j=>n≤j):=free.tails ⟨n,fun _ r=>r⟩
  obtain ⟨j,r,c,o⟩:=Ultra.exists_at (free.both high (free.both (tiny_follows cp η g)
    (free.every (sectors k) (fun j i=>Box η (M j i-L i)) (fun i h=>q i h η g))))
  apply (p j).2
  intro s t x y Z raw j' w h
  apply f (Nat.le_trans r j') w raw.gr raw.th raw.sh raw.gp raw.bx
  intro u v
  have u':=tiny_pos K j
  obtain ⟨M',θ,l,a,x₁,x₂,x₃,x₄⟩:=h u v
  refine ⟨M',θ,?_,?_,?_,?_,?_,?_⟩
  · intro i i'
    have t₁:=o i i'
    have t₂:=l i i'
    unfold Box at c t₁ t₂ ⊢;grind
  · intro i
    have t:=a i
    unfold Box at c t ⊢;grind
  · unfold Box at c x₁ ⊢;grind
  · unfold Box at c x₂ ⊢;grind
  · unfold Box at c x₃ ⊢;grind
  · unfold Box at c x₄ ⊢;grind

end
end Aperture101.Glint

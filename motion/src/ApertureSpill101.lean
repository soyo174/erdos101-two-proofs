import ApertureSpokes101
/- Physical charts in arbitrarily small simultaneous dual windows still give infinitely many distinct angular limits. -/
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

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

abbrev ViewTest (ι K:Type) := Nat→(ι→K)→(ι→K)→K→Prop
variable {F':ViewTest ι K} {c' d':ι→K}

def Eludes (V:Type) (R L:K) (D:Nat) (ℓ:List ι) (o:Role) (P:ViewTest ι K):Prop:=
  ∃N n:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
       {Y:V→ι→K} {σ τ:Quad V→ι→K},
    N≤s.length → Raw s t x y W R → ArrayLift t x ℓ Y σ τ L →
      D*count t (fun e=>P n (σ e) (τ e) (x (name o e))) < s.length^2

def Smear (V:Type) (R L:K) (D:Nat) (ℓ:List ι) (o:Role) (P:ViewTest ι K)
    (n:Nat) (a b:ι→K) : Prop:=
  (∀i∈ℓ,Box L (a i) ∧ Box L (b i)) ∧
  ∃s:List V,∃t:List (Quad V),∃x y:V→K,∃W:Quad V→K×K,∃σ τ:Quad V→ι→K,
    n+1≤s.length ∧ s.length^2≤salary D ℓ.length*t.length ∧ Raw s t x y W R ∧
    FixedSpan t ℓ σ τ L (tiny K n) a b ∧ ∀e∈t,P n (σ e) (τ e) (x (name o e))

theorem smear_at (cg:Cages V K) (cp:Supremum K) (hd:0<D)
    (f:¬Eludes V R L D ℓ i' F') (n:Nat):∃a b:ι→K,Smear V R L D ℓ i' F' n a b:=by
  obtain ⟨m,h⟩:=center_narrow cg cp D (n+1) hd (tiny_pos K n) L ℓ
  apply Classical.byContradiction
  intro no
  apply f
  refine ⟨m+1,n,by omega,?_⟩
  intro s t x y W Y σ τ p r l
  apply Nat.lt_of_not_ge
  intro bad
  let T:=Net.part t (fun e=>F' n (σ e) (τ e) (x (name i' e)))
  have sub:T.Sublist t:=List.filter_sublist
  obtain ⟨u,f,_,v,w,g,o,a,b,cl⟩:=h (r.restrict sub) bad (by omega)
    (l.shorten sub.subset (fun _ m=>m))
  exact no ⟨a,b,fun i m=>⟨(cl i m).1,(cl i m).2.1⟩,u,f,x,y,W,σ,τ,g,o,w,cl,
    fun _ m=>(Net.mem.mp (v.subset m)).2⟩

def Glimpse (P:ViewTest ι K) (a b:ι→K) (x:K) :=
  ∃C D:Nat→ι→K,∃X:Nat→K,
   (∀i,Follows free (fun n=>C n i) (a i)) ∧ (∀i,Follows free (fun n=>D n i) (b i)) ∧
   Follows free X x ∧ free.p (fun n=>P n (C n) (D n) (X n))

theorem tiny_touch {u v:Nat→K} (cp:Supremum K) (a:Follows free u x)
    (e:free.p (fun n=>Box (tiny K n) (v n-u n))):Follows free v x:=by
  intro δ p
  obtain ⟨w,h,q⟩:=scale_down (w:=(2:K)) (by grind) p
  apply free.more (free.both e (free.both (a w h) (tiny_follows cp w h)))
  intro n h
  unfold Box at *
  grind

theorem glimpse_at (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    {a b:Nat→ι→K} (f:∀n,Smear V R L D ℓ i' F' n (a n) (b n))
    (cv:∀i,Follows free (fun n=>a n i) (c' i)) (dv:∀i,Follows free (fun n=>b n i) (d' i))
    (all:∀i,i∈ℓ) (l:List K) : ∃x:K,x∉l ∧ Glimpse F' c' d' x:=by
  obtain ⟨m,_,ε,ep,at₀⟩:=solo_rare law cg bar cp R (salary D ℓ.length) (l.length+1) i'
  have available (n:Nat) : ∃q:(ι→K)×(ι→K)×K, m≤n →
       (∀i,Box (tiny K n) (q.1 i-a n i) ∧ Box (tiny K n) (q.2.1 i-b n i)) ∧
       Box R q.2.2 ∧ F' n q.1 q.2.1 q.2.2 ∧ ∀v∈l,¬Box ε (q.2.2-v):=by
    by_cases a':m≤n
    · obtain ⟨s,t,x,y,W,σ,τ,g,z,r,c,p⟩:=(f n).2
      have h:0<t.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) z)
      obtain ⟨e,he,clear⟩:=evade_fee (a:=fun v e=>Box ε (x (name i' e)-v)) l h
        (Nat.lt_succ_self _) (fun _ _=>Nat.le_of_lt (at₀ (by omega) z r _))
      exact ⟨(σ e,τ e,x (name i' e)),fun _=>⟨fun i=>(c i (all i)).2.2 _ he,
        r.bx _ (incident_mem r.gr he (by cases i' <;> simp [name,attends])),p _ he,clear⟩⟩
    exact ⟨(a n,b n,0),fun p=>(a' p).elim⟩
  let q n:=(available n).choose
  have a':free.p (fun n=>m≤n):=free.tails ⟨m,fun _ i=>i⟩
  obtain ⟨x,lim⟩:=Germ.bounded (x:=fun n=>(q n).2.2) cp
    (free.more a' (fun n h=>((available n).choose_spec h).2.1))
  refine ⟨x,?_,fun n=>(q n).1,fun n=>(q n).2.1,_,?_,?_,lim,
    free.more a' (fun n h=>((available n).choose_spec h).2.2.1)⟩
  · intro h
    obtain ⟨n,r,b⟩:=Ultra.exists_at (free.both a' (lim ε ep))
    exact ((available n).choose_spec r).2.2.2 x h b
  · exact fun i=>tiny_touch cp (cv i) (free.more a' (fun n h=>(((available n).choose_spec h).1 i).1))
  exact fun i=>tiny_touch cp (dv i) (free.more a' (fun n h=>(((available n).choose_spec h).1 i).2))

theorem many_glimpses (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (hd:0<D) (all:∀i,i∈ℓ) (f:¬Eludes V R L D ℓ i' F'):
    ∃a b:ι→K,∀l:List K,∃x:K,x∉l ∧ Glimpse F' a b x:=by
  let h n:=smear_at cg cp hd f n
  let a n:=(h n).choose
  let b n:=(h n).choose_spec.choose
  have z(n:Nat):Smear V R L D ℓ i' F' n (a n) (b n):=(h n).choose_spec.choose_spec
  let c i:=Germ.bounded (x:=fun n=>a n i) cp (free.all fun n=>((z n).1 i (all i)).1)
  let d i:=Germ.bounded (x:=fun n=>b n i) cp (free.all fun n=>((z n).1 i (all i)).2)
  exact ⟨fun i=>(c i).choose,fun i=>(d i).choose,glimpse_at law cg bar cp z
    (fun i=>(c i).choose_spec) (fun i=>(d i).choose_spec) all⟩

end
end Aperture101.Motion

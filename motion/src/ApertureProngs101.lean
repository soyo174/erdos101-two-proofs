import AperturePaint101
/- Dense approximate incidences force approximate line-tangency in a full frame of scalar lifts. -/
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

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

def Scrape (η:K) (f:(ι→K)→K) (G:(ι→K)→(ι→K)→K):ViewTest ι K:=
  fun n p q x=>Box (tiny K n) (f (stroke p q x)) ∧ ¬Box η (G (stroke p q x) p)

theorem stroke_limit
    (a:∀i,Follows A (fun n=>a₁ n i) (p i)) (b:∀i,Follows A (fun n=>b₁ n i) (q i))
    (h:Follows A u₁ x):
    ∀i,Follows A (fun n=>stroke (a₁ n) (b₁ n) (u₁ n) i) (stroke p q x i):=
  fun i=>follows_add ((a i).prod h) (b i)

theorem fails_scrape (cp:Supremum K) (m:Paint n fn grd) (ep:0<η)
    (s:Glimpse (Scrape η fn grd) p q x):
    fn (stroke p q x)=0 ∧ grd (stroke p q x) p≠0:=by
  obtain ⟨a,b,u,i,j,k,l⟩:=s
  obtain ⟨g,h⟩:=m.limit (stroke_limit i j k) i
  have z:Follows free (fun n=>fn (stroke (a n) (b n) (u n))) 0:=by
    apply tiny_touch cp (Follows.fixed free (0:K))
    apply free.more l
    intro n u
    rw [show ∀x:K,x-0=x by intros;grind]
    exact u.1
  refine ⟨same_limit g z rfl,?_⟩
  intro f
  rw [f] at h
  obtain ⟨n,v,r⟩:=Ultra.exists_at (free.both (h η ep) l)
  rw [show ∀x:K,x-0=x by intros;grind] at v
  exact r.2 v

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem paints_line (m:Paint n fn grd)
    (u:∀l:List K,∃x:K,x∉l ∧ fn (stroke p q x)=0):
    (fun x=>fn (stroke p q x))=(fun _=>0):=by
  obtain ⟨k,h⟩:=m.along p q
  obtain ⟨c,hc⟩:=Glint.from_degree h ()
  funext t
  by_cases j:∃i<k,c i≠0
  · obtain ⟨l,_,a⟩:=few_roots j
    obtain ⟨x,b,r⟩:=u l
    exact False.elim (b (a _ ((hc x).symm.trans r)))
  exact (hc t).trans (stripe_zero (fun i b=>Classical.byContradiction (fun r=>j ⟨_,b,r⟩)) _)

theorem direction_eludes (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (hd:0<D) (all:∀i,i∈ℓ) (m:Paint n fn grd) (ep:0<η) (R L:K) (o:Role):
    Eludes V R L D ℓ o (Scrape η fn grd):=by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,q,u⟩:=many_glimpses law cg bar cp hd all no
  have z:(fun x=>fn (stroke p q x))=(fun _=>0):=by
    apply paints_line m
    intro l
    obtain ⟨x,b,r⟩:=u l
    exact ⟨_,b,(fails_scrape cp m ep r).1⟩
  obtain ⟨x,_,r⟩:=u []
  have d:=m.along_grad p q x
  rw [z] at d
  exact (fails_scrape cp m ep r).2 (d.unique (Sundial.Grad.constants free x 0) cp)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ArrayLift.hit (l:ArrayLift t g ℓ Y' σ τ L) (all:∀i,i∈ℓ) (r:e'∈t) (o:Role):
    Y' (name o e')=stroke (σ e') (τ e') (g (name o e')):=by
  funext i
  exact l.lines i (all i) _ r o

theorem tangent_sparse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (hd:0<D) (all:∀i,i∈ℓ) (m:Paint n fn grd) (ep:0<η) (R L:K) (o:Role):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
       {Y:V→ι→K} {σ τ:Quad V→ι→K}, N≤s.length→Raw s t x y W R→ArrayLift t x ℓ Y σ τ L→
       D*count t (fun e=>Box δ (fn (Y (name o e))) ∧ ¬Box η (grd (Y (name o e)) (σ e)))
       < s.length^2:=by
  obtain ⟨N,k,p,a⟩:=direction_eludes law cg bar cp hd all m ep R L o
  refine ⟨N,p,_,tiny_pos K k,?_⟩
  intro s t x y W Y σ τ n r l
  apply Nat.lt_of_le_of_lt _ (a n r l)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e he
  rw [l.hit all he o]
  exact fun h=>h

end
end Aperture101.Motion

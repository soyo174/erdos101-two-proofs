import BandPencil101
import BandPhase101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


variable [Field K] {F : V → Map K} {G : Type} [IntModule G]

structure Ledger (t : List E) (a b c : E → V) (u v : V → K) (F : V → Map K)
    (x y z : V → G) : Prop where
  add : ∀e∈t,x (a e)+z (c e)=y (b e)
  first : ∀e∈t,∀f∈t,x (a e)=x (a f) ↔ u (a e)=u (a f)
  snd : ∀e∈t,∀f∈t,y (b e)=y (b f) → v (b e)=v (b f)
  line : ∀e∈t,∀f∈t,z (c e)=z (c f) → F (c e)=F (c f) ∨ u (a e)=u (a f)

def possible (t : List E) (a b c : E → V) (u v : V → K) (F : V → Map K) :=
  ∃ (G:Type) (_:IntModule G) (x y z : V → G), Ledger t a b c u v F x y z

theorem parallel (h : Rides t a b c u v F)
    (g : ∃m,∀e∈t,(F (c e)).m=m) : possible t a b c u v F := by
  obtain ⟨m,r⟩ := g
  refine ⟨K,inferInstance,fun i => m*u i,v,fun i => (F i).c,?_,?_,?_,?_⟩
  · intro e he
    change m*u (a e)+(F (c e)).c=v (b e)
    rw [←r e he]
    exact h e he
  · intro e he f _
    have z : m≠0 := (r e he) ▸ (F (c e)).nz
    grind
  · exact fun _ _ _ _ p => p
  exact fun e he f hf p => Or.inl (Map.ext ((r e he).trans (r f hf).symm) p)

theorem through (h : Rides t a b c u v F) {p q : K} (g : ∀e∈t,(F (c e)).atX p=q)
    (ne : ∀e∈t,u (a e)≠p) : possible t a b c u v F := by
  have e (i) (hi : i∈t) : (u (a i)-p)*(F (c i)).m=v (b i)-q := by
    have l := h _ hi
    have r := g _ hi
    unfold Map.atX at *
    grind
  have x (i) (hi : i∈t) : u (a i)-p≠0 := by have := ne _ hi; grind
  have y (i) (hi : i∈t) : v (b i)-q≠0 := by
    rw [←e i hi];have := x i hi; have := (F (c i)).nz; grind
  refine ⟨Phase K,inferInstance,fun i => Phase.pin (u i-p),fun i => Phase.pin (v i-q),
    fun i => Phase.pin (F i).m,?_,?_,?_,?_⟩
  · intro i hi
    apply Phase.ext
    rw [Phase.val_join,Phase.unpin (x i hi),Phase.unpin (F (c i)).nz,Phase.unpin (y i hi)]
    exact e i hi
  · intro i hi j hj
    constructor
    · intro eq
      have l := congrArg Phase.val eq
      rw [Phase.unpin (x i hi),Phase.unpin (x j hj)] at l
      grind
    intro eq; rw [eq]
  · intro i hi j hj eq
    have l := congrArg Phase.val eq
    rw [Phase.unpin (y i hi),Phase.unpin (y j hj)] at l
    grind
  intro i hi j hj eq
  have l := congrArg Phase.val eq
  rw [Phase.unpin (F (c i)).nz,Phase.unpin (F (c j)).nz] at l
  left; refine Map.ext l ?_
  have r := (g _ hi).trans (g _ hj).symm
  unfold Map.atX at r
  rw [l] at r;grind

theorem encode (h : Rides t a b c u v F) (g : Single t c F) :
    ∃L : List E,L.Sublist t ∧ t.length≤2*L.length ∧ possible L a b c u v F := by
  rcases g with m|⟨p,q,f⟩
  · exact ⟨t,.refl _,by omega,parallel h m⟩
  let Q := fun e => u (a e)=p
  have len := cntSplit t Q
  by_cases m : t.length ≤ 2*count t Q
  · refine ⟨Hol.select t Q,List.filter_sublist,m,K,inferInstance,
      fun _ => 0,fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩
    · intros;grind
    · intro i hi j hj
      exact iff_of_true rfl ((select_in hi).2.trans (select_in hj).2.symm)
    · intro i hi j hj _
      have a1 (e) (z : e∈Hol.select t Q) : v (b e)=q := by
        obtain ⟨et,ex⟩ := select_in z
        rw [←h e et,show u (a e)=p from ex,f _ et]
      exact (a1 i hi).trans (a1 j hj).symm
    exact fun _ a _ b _ => Or.inr ((select_in a).2.trans (select_in b).2.symm)
  refine ⟨Hol.select t (fun e => ¬Q e),List.filter_sublist,?_,?_⟩
  · change t.length≤2*count t (fun e => ¬Q e)
    omega
  exact through (fun i z => h i (select_in z).1)
    (fun i z => f i (select_in z).1) (fun _ z => (select_in z).2)

end
end Array101.Band
#print axioms Array101.Band.encode
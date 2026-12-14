import BandTrace101
import ApertureGrid101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open CapAD101 (Quad)
open Aperture101 Aperture101.Meridian
open Array101.Hol.Physical (Barrier sides)
open CapVal101 CapViewAD101
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t : List (Quad V)} {a b c j : Quad V → V} {u v x y : V → K}
  {F : V → Map K} {w : Quad V → K×K} {R : K} {n d k A : Nat}

open Aperture101.Net (dots)
variable {i o r q b' p : Role} {I : Nat}

theorem no_pair (law : Abel.NoCode V K) (bar : Barrier V K) (cp : Supremum K)
    (ne : i≠o) : ¬ Crowded V R d i o := by
  intro heavy
  obtain ⟨D,pos,get⟩ := Aperture101.Day.grid_raw cp heavy
  obtain ⟨r,q,b,p,k,view⟩ := pivot V i o ne
  obtain ⟨A,mark⟩ := Sundial.arch cp R
  obtain ⟨J,P,jp,_,fold⟩ := coalesce law bar cp pos (Nat.succ_pos A) k
  obtain ⟨s,t,x,y,w,non,g⟩ := get (P+1) (J^2) (Nat.succ_pos _)
  obtain ⟨x',y',Z,real⟩ := g.physical
  have cnt := (sides real.gr).2.2
  have big : J≤s.length := by
    apply Nat.le_of_not_lt
    intro e
    have := Nat.pow_le_pow_left (Nat.le_of_lt e) 2
    omega
  have sample : Raw s t x' y' Z ((A+1:Nat):K) := by
    refine ⟨real.gr,real.th,real.sh,real.gp,?_⟩
    intro z hz
    have := real.bx z hz
    rw [Semiring.natCast_succ]
    unfold Box at *
    grind
  obtain ⟨F,z,on,guard,recover⟩ := view_record g view (by omega)
  obtain ⟨L,sub,sz,work⟩ := fold big g.density sample z on guard view.view
  have lp : 0<L.length := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by omega : 0<t.length) cnt) sz)
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos lp
  have len : L.length≤(block t w (w e)).length := by
    refine (real.gr.nd.sublist sub).length_le_of_subset ?_
    intro f hf
    obtain ⟨a',b'⟩ := work f hf e he
    exact picked.mpr ⟨sub.subset hf,recover _ (sub.subset hf) _ (sub.subset he) a' b'⟩
  have m := Nat.le_trans (Nat.mul_le_mul_left (P+1) len) (g.small (w e))
  rw [Nat.add_mul,Nat.one_mul] at m
  omega

theorem separated (law : Abel.NoCode V K) (bar : Barrier V K) (cp : Supremum K)
    (ne : i≠o) (R : K) (d : Nat) :
    ∃m:Nat,∃ε:K,0<ε ∧ ∀{s:List V} {t:List (Quad V)} {x y : V → K} {Z : Quad V → K×K},
    m≤s.length → s.length^2≤d*t.length → Raw s t x y Z R → ¬Cluster i o t x ε := by
  apply Classical.byContradiction
  intro h
  apply no_pair (R:=R) (d:=d) law bar cp ne
  intro m ε pos
  apply Classical.byContradiction
  intro no
  refine h ⟨m,ε,pos,?_⟩
  intro s t x y Z big dense src cls
  exact no ⟨⟨s,t,x,y,Z⟩,src,cls,big,dense⟩

/-- A uniform sparse bound for two arbitrary, even sample-dependent
directions, without any condition on the cross-ratio. -/
theorem avoid_two (law : Abel.NoCode V K) (bar : Barrier V K) (cp : Supremum K)
    (ne : i≠o) (R : K) (d Q : Nat) :
    ∃m:Nat, 0<m ∧ ∃ε:K,0<ε ∧ ∀{s:List V} {t:List (Quad V)} {x y : V → K} {Z : Quad V → K×K},
    m≤s.length → s.length^2≤d*t.length → Raw s t x y Z R →
    ∀u v:K,Q*count t (fun e => Box ε (x (name i e)-u) ∧ Box ε (x (name o e)-v)) ≤ t.length := by
  obtain ⟨m,ε,z,g⟩ := separated law bar cp ne R (d*Q)
  let a := ε*(1+1)⁻¹
  have small : a+a=ε := by
    have := Field.mul_inv_cancel (by grind : (1:K)+1≠0)
    unfold a;grind
  refine ⟨m+1,Nat.succ_pos _,a,by grind,?_⟩
  intro s t x y Z big den real u v
  let f := fun e => Box a (x (name i e)-u) ∧ Box a (x (name o e)-v)
  let l := Hol.select t f
  have sub : l.Sublist t := List.filter_sublist
  apply Nat.le_of_not_lt
  intro h
  have room : s.length^2≤d*Q*l.length := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans den (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
  refine g (by omega : m≤s.length) room (real.restrict sub) ?_
  intro e he j hj
  obtain ⟨r,r'⟩ := (select_in he).2
  obtain ⟨q,q'⟩ := (select_in hj).2
  unfold Box at *
  grind
end
end Array101.Band
#print axioms Array101.Band.no_pair
#print axioms Array101.Band.separated
#print axioms Array101.Band.avoid_two
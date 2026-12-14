import ApertureFirebreak101
/- Removing vertical, singular and line-component exceptions with two explicit vertical tests. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem RayPoly.kernel (p:RayPoly d f₀) (g:∃z,f₀ z≠0) :
    ∃l:List K,l.length≤d ∧ ∀a:K,f₀ a=0→a∈l:=by
  obtain ⟨u,q⟩:=p
  obtain ⟨z,o⟩:=g
  rw [q] at o
  have m:∃i<d,u i≠0:=Classical.byContradiction fun n=>o
    (stripe_zero (fun i j=>Classical.byContradiction fun e=>n ⟨i,j,e⟩) _)
  obtain ⟨l,k,q'⟩:=few_roots m
  exact ⟨l,k,fun i h=>q' _ ((q i).symm.trans h)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ScreenPoly.vertical (p:ScreenPoly K d P₂) (a:K):
    RayPoly d (P₂ a):=by
  induction p with
  | zero=>exact ⟨fun _=>0,fun z=>(stripe_zero (by simp) z).symm⟩
  | mono c i j h=>
    exact ⟨fun n=>if n=j then c*a^i else 0,
      fun z=>(stripe_single (show j<d by omega) _ z).symm⟩
  | sub _ _ p q=>exact p.sub q

theorem escape_list (l:List K):∃t:K,∀v∈l,v<t:=by
  induction l with
  | nil=>exact ⟨0,by simp⟩
  | cons x l ih=>
    obtain ⟨v,q⟩:=ih
    by_cases e:x<v
    · exact ⟨v,fun z w=>by rcases List.mem_cons.mp w with rfl|j;exact e;exact q _ j⟩
    refine ⟨x+1,?_⟩
    intro z w
    rcases List.mem_cons.mp w with rfl|j
    · grind
    have:=q _ j
    grind

def liveCurve (P:K→K→K):= ∃x y,P x y≠0
def frozen (P:K→K→K) (i j:K):= ∀x,P x (j-x*i)=0

def fromTests (u v:K) (z:K×K):K×K:=
  let b:=(z.1-z.2)/(v-u)
  (b,z.1+u*b)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem read_tests (u v x y:K) (n:u≠v):
    fromTests u v (y-u*x,y-v*x)=(x,y):=by
  have e:(y-u*x-(y-v*x))/(v-u)=x:=by
    rw [Field.div_eq_mul_inv,show y-u*x-(y-v*x)=x*(v-u) by grind,
      Semiring.mul_assoc,Field.mul_inv_cancel (show v-u≠0 by grind),Semiring.mul_one]
  unfold fromTests
  simp only [e]
  grind

theorem ScreenPoly.whole (p:ScreenPoly K d P₂) (g:liveCurve P₂):
    ∃l:List (K×K),l.length≤d*d ∧ ∀a b:K,frozen P₂ a b→(a,b)∈l:=by
  obtain ⟨u,y,r⟩:=g
  have m:RayPoly (d+d) (fun z=>P₂ z y):=by
    have f:(fun z=>P₂ z (y-z*0))=(fun z=>P₂ z y):=by funext;grind
    rw [←f];exact p.line _ _
  obtain ⟨j,_,h⟩:=m.kernel ⟨_,r⟩
  obtain ⟨v,b⟩:=escape_list (u::j)
  have n:u≠v:=by have:=b _ (List.mem_cons_self ..);grind
  have t:P₂ v y≠0:=by
    intro a
    have:=b _ (List.mem_cons_of_mem u (h _ a))
    grind
  obtain ⟨A,al,ah⟩:=(p.vertical u).kernel ⟨y,r⟩
  obtain ⟨B,bl,bh⟩:=(p.vertical v).kernel ⟨y,t⟩
  refine ⟨(pairs A B).map (fromTests u v),?_,?_⟩
  · rw [List.length_map,Net.prod_len]
    exact Nat.mul_le_mul al bl
  intro a b r
  apply List.mem_map.mpr
  exact ⟨_, Net.pair_iff.mpr ⟨ah _ (r u),bh _ (r v)⟩, read_tests _ _ a b n⟩

def meeting (j:(K×K)×(K×K)):K×K:=
  let t:=fromTests j.1.1 j.2.1 (j.1.2,j.2.2)
  (-t.1,t.2)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem meet_exact {i j:V} (a:On x y p₀ i) (b:On x y p₀ j) (g:x i≠x j):
    meeting ((x i,y i),(x j,y j))=p₀:=by
  have t:(y i,y j)=(p₀.2-x i*(-p₀.1), p₀.2-x j*(-p₀.1)):=by
    unfold On at *;grind
  change (-(fromTests (x i) (x j) (y i,y j)).1,
    (fromTests (x i) (x j) (y i,y j)).2)=p₀
  rw [t,read_tests _ _ _ _ g]
  grind

theorem ScreenPoly.knots (p:ScreenPoly K d P₂) (g:liveCurve P₂) (x y:V→K):
    ∃l:List (K×K),l.length≤d*d*(d*d) ∧
      ∀{i j:V} {p₀:K×K},On x y p₀ i → On x y p₀ j → x i≠x j →
        frozen P₂ (x i) (y i)→frozen P₂ (x j) (y j)→p₀∈l:=by
  obtain ⟨l,b,f⟩:=p.whole g
  refine ⟨(pairs l l).map meeting,?_,?_⟩
  · rw [List.length_map,Net.prod_len]
    exact Nat.mul_le_mul b b
  intro i j z a b n u v
  exact List.mem_map.mpr ⟨_,Net.pair_iff.mpr ⟨f _ _ u,f _ _ v⟩,meet_exact a b n⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ScreenPoly.covers (p:ScreenPoly K d P₂) (x y:V→K):
    ∃L:V→List (K×K),(∀i,(L i).length≤d+d) ∧
      ∀i:V,∀z:K×K,On x y z i → P₂ z.1 z.2=0 → ¬frozen P₂ (x i) (y i)→z∈L i:=by
  have b (i:V):∃l:List (K×K),l.length≤d+d ∧
      ∀z:K×K,On x y z i → P₂ z.1 z.2=0 → ¬frozen P₂ (x i) (y i)→z∈l:=by
    by_cases a:frozen P₂ (x i) (y i)
    · exact ⟨[],Nat.zero_le _,fun _ _ _ no=>(no a).elim⟩
    obtain ⟨l,n,f⟩:=(p.line (x i) (y i)).kernel (not_forall.mp a)
    refine ⟨l.map (fun t=>(t,y i-t*x i)),by rw [List.length_map];exact n,?_⟩
    intro z q u _
    have e:y i-z.1*x i=z.2:=by unfold On at q;grind
    exact List.mem_map.mpr ⟨z.1,f _ (by simp only [e,u]),by simp only [e]⟩
  exact ⟨fun i=>(b i).choose,fun i=>(b i).choose_spec.1,fun i=>(b i).choose_spec.2⟩

end
end Aperture101.Glint

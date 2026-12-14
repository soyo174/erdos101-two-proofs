import ApertureHaloFence101
/- A single positive-event trajectory with the angular rank bound conditioned on every selected finite view. -/
namespace Aperture101.Dial
open Lean.Grind Classical Trace Drift Germ Meridian Sundial Day
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K] {A:Ultra} {x y z r t a b c:K} {u v w:Nat→K}
    {J:Nat→List K} {S T U V F G:K→Prop} {f g:Nat→K→Prop}
    {s l q:List K} {L L':Nat→List K} {m n k d i j:Nat}

variable {θ:Role→K} {α:Nat→Role→K} {roles:List Role} {i₀ j₀ k₀:Role}

open Array101.Abel Array101.Abel.Palette Array101.Hol.Physical
variable {V₀:Type}

open CapVal101 CapViewAD101 Variation Array101.Hol
open CapAD101 (Quad)
open Net (part mem cell dots Shines)
variable {B D p:Nat} {R:Nat→Sheet V₀ K B D} {z₀:Nat→Quad V₀}

variable {P: Nat→Quad V₀→Prop}

theorem arc (law:NoCode V₀ K) (cg:Cages V₀ K) (bar:Barrier V₀ K) (cp:Supremum K)
    (l:Germ.Ready R) (hd:0<D) (hb:0<B) (b:Base S)
    (ls:Listed S L) (gnd:Nat→K) (hp:0<p)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (other:Nat→GermTest V₀) (d:∀j,Fence A R (other j))
    (seed:Nat→List (Meter V₀ K)) (U:Nat→List (Relation K)) (base:V₀) (Q:Nat→View R) :
    let F:=network cp base A R L seed
    let T:=permanent cp F A
    ∃(z:Nat→Quad V₀) (a:List Key→K) (v:List Key→Role→K),
      A.p (fun n=>P n (z n)) ∧ Orbit A S R gnd p z a ∧
      (∀w j,¬other j (path R z w)) ∧
      Controls T (visible A S R z) (8192*Horizon.limitSize B D) ∧
      ∀w,(∀q,visible A S R z (v w q)) ∧
        Zenith cp F A S R (path R z w) (v w) (a w) ∧
        avoidsEvery V₀ U (v w) ∧ Satellite cp F A R (path R z w) (v w) ∧
        Gleam T A Q (path R z w) (v w):=by
  let F:=network cp base A R L seed
  let T:=permanent cp F A
  let z₀:Nat→Quad V₀:=fun _=>⟨base,base,base,base⟩
  let J:=fun n=>(library cp F n).map (readOrZero A z₀)
  have lst:Listed T J:=list_permanent cp F A z₀
  obtain ⟨z,a,v,h,o,r,k,j⟩:=galaxy law cg bar cp l hd hb b ls gnd hp few
    (fun j z=>other j z ∨ any_exception T J A Q j z)
    (fun j=>(d j).or (all_fences l hd hb (halos law cg bar cp lst) Q j)) seed U base
  refine ⟨z,a,v,h,o,fun w i g=>r w i (.inl g),k,?_⟩
  intro w
  obtain ⟨f,u,t,q⟩:=j w
  exact ⟨f,u,t,q,clear cp lst u.toPerson (fun n g=>r w n (.inr g))⟩

def focusLens (R:Nat→Sheet V₀ K B D) (γ δ η:Nat→K) : View R :=
  affine R γ (fun _=>0) (fun n=>-δ n) (fun _=>0) γ (fun n=>-η n)

theorem read_screen {γ δ η:Nat→K} (w:screenLine A R z₀ γ δ η x y) :
    Reads A (focusLens R γ δ η) z₀ x y:=by
  constructor
  · apply transfer w.1
    apply A.all
    intro n
    change imageOf (R n).Z (γ n) 0 (-δ n) (z₀ n)=_
    unfold imageOf;grind
  apply transfer w.2
  apply A.all
  intro n
  change imageOf (R n).Z 0 (γ n) (-η n) (z₀ n)=_
  unfold imageOf;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem five (w:Bright (Gen S [x,y]) θ) (h:Free S [x,y])
    (dep:Dep (Gen S [x,y]) (crossRatio θ)) (ij:i₀≠j₀) (ik:i₀≠k₀) (jk:j₀≠k₀):
    Free S [x,y,θ i₀,θ j₀,θ k₀] :=
  freeOver h (Gen.base _ _) (Gen.sub _ _) (fun _ a=>Gen.has _ a)
    (w.three dep _ _ _ ij ik jk)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem four (w:Bright (Gen S [x,y]) θ) (h:Free S [x,y]) :
    ∃i j:Role,i≠j ∧ Free S [x,y,θ i,θ j]:=by
  obtain ⟨i,j,d,g⟩:=w.two
  exact ⟨i,j,d,freeOver h (Gen.base _ _) (Gen.sub _ _) (fun _ a=>Gen.has _ a) g⟩

theorem visible_rank {γ δ η:Nat→K} {cp:Supremum K} {seed:Nat→List (Meter V₀ K)}
    {base:V₀} {Q:Nat→View R}
    (w:screenLine A R z₀ γ δ η x y) (touched:touched A R z₀)
    (meter:lensHeight R γ δ η∈seed m) (view:Q k=focusLens R γ δ η)
    (p:Zenith cp (network cp base A R L seed) A S R z₀ θ t)
    (sat:Satellite cp (network cp base A R L seed) A R z₀ θ)
    (gleam:Gleam (permanent cp (network cp base A R L seed) A) A Q z₀ θ):
    let T:=permanent cp (network cp base A R L seed) A
    (T x ∧ T y) ∨
      ((∃i j:Role,i≠j ∧ Free T [x,y,θ i,θ j]) ∧
       (Dep (Gen T [x,y]) (crossRatio θ)→
         ∀i j l:Role,i≠j→i≠l→j≠l→Free T [x,y,θ i,θ j,θ l])):=by
  intro T
  have a:=gleam k x y (by rw [view];exact read_screen w)
  rcases w.location touched meter p sat with g|g
  · exact .inl g
  exact .inr ⟨four a g,fun h _ _ _ d e f=>five a g h d e f⟩

end
end Aperture101.Dial

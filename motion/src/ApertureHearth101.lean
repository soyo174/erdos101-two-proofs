import ApertureBream101
/- Arbitrarily small real parameters differentiable over any prescribed finite set of constants. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Parallel
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Array101.Wave (Strong)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {L:Nat→List K} {ν:Quad V→K} {e₀:Quad V} {p₀:V}

theorem interior (cp:Supremum K) (t:x<y):∃z:K,x<z ∧ z<y:=by
  have b:Base (fun _:K=>True):=⟨trivial,trivial,fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial⟩
  obtain ⟨z,_,a,e⟩:=Meridian.between cp b t
  exact ⟨z,a,e⟩

theorem refine_gap (cp:Supremum K) (t:x<y) (l:List K):
    ∃a b:K,x<a ∧ a<b ∧ b<y ∧ ∀z∈l,z<a ∨ b<z:=by
  induction l with
  | nil=>
    obtain ⟨a,c,r⟩:=interior cp t
    obtain ⟨b,d,e⟩:=interior cp r
    exact ⟨a,b,c,d,e,by simp⟩
  | cons z l ih=>
    obtain ⟨a,b,c,d,e,h⟩:=ih
    by_cases i:z≤a
    · obtain ⟨w,s,j⟩:=interior cp d
      refine ⟨w,b,by grind,j,e,?_⟩
      intro u m
      rcases List.mem_cons.mp m with rfl|k
      · exact .inl (by grind)
      have :=h _ k
      grind
    obtain ⟨v,p,q⟩:=interior cp (show a<z by grind)
    by_cases w:v<b
    · refine ⟨a,v,c,p,by grind,?_⟩
      intro u m
      rcases List.mem_cons.mp m with rfl|k
      · exact .inr q
      have :=h _ k
      grind
    exact ⟨a,b,c,d,e,fun _ m=>(List.mem_cons.mp m).elim (fun h=>.inr (by grind)) (h _)⟩

def Interval (K:Type) [LT K]:={p:K×K // p.1<p.2}

theorem escaped (cp:Supremum K) (t:x<y) (L:Nat→List K):
    ∃z:K,x<z ∧ z<y ∧ ∀n,z∉L n:=by
  let cut (n:Nat) (u:Interval K):=refine_gap cp u.property (L n)
  let update (n:Nat) (u:Interval K):Interval K:=
    ⟨⟨(cut n u).choose,(cut n u).choose_spec.choose⟩,(cut n u).choose_spec.choose_spec.2.1⟩
  let r:=Nat.rec (motive:=fun _=>Interval K) (⟨(x,y),t⟩:Interval K) update
  let a (n:Nat):=(r n).val.1
  let b (n:Nat):=(r n).val.2
  have next (n:Nat):a n<a (n+1) ∧ a (n+1)<b (n+1) ∧ b (n+1)<b n ∧
      ∀z∈L n,z<a (n+1) ∨ b (n+1)<z:=(cut n (r n)).choose_spec.choose_spec
  have nest (i j:Nat) (w:i≤j):a i≤a j ∧ b j≤b i:=by
    induction j with
    | zero=>have :i=0:=by omega
            subst i;exact ⟨Std.le_refl _,Std.le_refl _⟩
    | succ j ih=>
      by_cases p:i≤j
      · exact ⟨Std.le_trans (ih p).1 (Std.le_of_lt (next j).1),
          Std.le_trans (Std.le_of_lt (next j).2.2.1) (ih p).2⟩
      have :i=j+1:=by omega
      subst i;exact ⟨Std.le_refl _,Std.le_refl _⟩
  have fixed (i:Nat):a i≤b i:=Std.le_of_lt (r i).property
  have top (i j:Nat):a i≤b j:=by
    by_cases p:i≤j
    · exact Std.le_trans (nest _ _ p).1 (fixed j)
    exact Std.le_trans (fixed i) (nest j i (by omega)).2
  obtain ⟨z,p,w⟩:=cp (fun v=>∃n,v=a n) ⟨_,0,rfl⟩ ⟨b 0,by
    rintro v ⟨n,rfl⟩;exact top n 0⟩
  have low (n:Nat):a n≤z:=p _ ⟨n,rfl⟩
  have high (n:Nat):z≤b n:=w _ (by rintro v ⟨j,rfl⟩;exact top j n)
  refine ⟨z,?_,?_,?_⟩
  · exact Std.lt_of_lt_of_le (next 0).1 (low 1)
  · exact Std.lt_of_le_of_lt (high 1) (next 0).2.2.1
  intro n h
  rcases (next n).2.2.2 z h with u|u
  · exact Std.not_lt_of_ge (low (n+1)) u
  · exact Std.not_lt_of_ge (high (n+1)) u


theorem clock (cp:Supremum K) (d:0<δ) (l:List K):
    ∃a:K,0<a ∧ a<δ ∧ ∃D:Pen K,D a=1 ∧ ∀x∈l,D x=0:=by
  let z:Nat→Quad Unit:=fun _=>⟨(),(),(),()⟩
  let seed:Nat→List (Meter Unit K):=fun _=>l.map (fun c _ _=>c)
  let S:=knows cp seed free z .A
  let L:=fun n=>(library cp seed n).map (readOrZero free z)
  obtain ⟨a,p,q,r⟩:=escaped cp d L
  have b:Base S:=known_base cp seed free z .A
  have nf:¬Dep S a:=by
    intro h
    obtain ⟨j,f,u,w⟩:=known_algebraic (cp:=cp) (seed:=seed) (A:=free) (z:=z) (q:=.A) h
    apply r j
    refine List.mem_map.mpr ⟨f,u,?_⟩
    have v:∃x:K,Follows free (testedAt f z .A) x:=⟨a,w⟩
    rw [readOrZero,dif_pos v]
    exact same_limit (Classical.choose_spec v) w rfl
  have e:∃D:Pen K,D.quiet S ∧ D a≠0:=by
    apply Classical.byContradiction
    intro v
    exact nf (Know.dep (characteristic K) b (fun P y=>Classical.byContradiction (fun h=>v ⟨P,y,h⟩)))
  obtain ⟨D,j,h⟩:=e
  refine ⟨a,p,q,D.times (D a)⁻¹,?_,?_⟩
  · change (D a)⁻¹ * D a=1
    have :=Field.mul_inv_cancel h
    grind
  intro x u
  have t:S x:=known_seed (cp:=cp) (seed:=seed) (A:=free) (z:=z) (q:=.A) (m:=0)
    (f:=fun _ _=>x) (List.mem_map_of_mem u) (Follows.fixed free _)
  change (D a)⁻¹ * D x=0
  rw [j t];grind

end Parallel

end
end Aperture101.Motion

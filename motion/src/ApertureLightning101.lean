import ApertureSolace101
/- A countable field simultaneously prices arbitrary polynomial and projective tests. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Hol (count)
variable {A:Ultra} {t l₁:Nat→List V} {pay:Nat→Nat}
  {P G:(Nat→V)→Prop} {q j:Nat}


open Meridian Glint
def Library (S:K→Prop):Prop:=Base S ∧ (∀x,Dep S x→S x) ∧ ∃L:Nat→List K,Listed S L

section
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem inventory (cp:Supremum K) (A:Ultra) (L:Nat→List K):
    ∃S:K→Prop,Library S ∧ ∀m:Nat,∀x∈L m,S x:=by
  let seed:Nat→List (Meter Unit K):=fun n=>(L n).map (fun x _ _=>x)
  let z:Nat→CapAD101.Quad Unit:=fun _=>⟨(),(),(),()⟩
  refine ⟨permanent cp seed A,⟨permanent_base ..,fun _ h=>permanent_closed h,
    ⟨_,list_permanent cp seed A z⟩⟩,?_⟩
  intro n x m y i
  have f:(fun _ _=>x)∈seed n:=List.mem_map.mpr ⟨x,m,rfl⟩
  exact known_seed f (Follows.fixed A x)

theorem Library.extend (g:Library S) (cp:Supremum K) (A:Ultra) (l:List K):
    ∃T:K→Prop,Library T ∧ Below S T ∧ ∀v∈l,T v:=by
  obtain ⟨L,p⟩:=g.2.2
  obtain ⟨T,b,e⟩:=inventory cp A (fun i=>L i++l)
  refine ⟨T,b,?_,fun v h=>e 0 v (List.mem_append_right _ h)⟩
  intro x j
  obtain ⟨n,m⟩:=p j
  exact e n x (List.mem_append_left _ m)

end

namespace Fog
theorem labeled {R:K→(Nat→V)→Prop} (g:Library S) (h:∀x,Fog A t pay (R x)):
    Fog A t pay (fun z=>∃x,S x ∧ R x z):=by
  obtain ⟨L,p⟩:=g.2.2
  apply (sequence (fun i=>finite (L i) (fun x _=>h x))).mono
  rintro z _ ⟨x,m,u⟩
  obtain ⟨n,a⟩:=p m
  exact ⟨n,x,a,u⟩

theorem motors {R:Motor K→(Nat→V)→Prop} (g:Library S) (h:∀M,Fog A t pay (R M)):
    Fog A t pay (fun z=>∃M:Motor K,(∀x∈M.script8,S x) ∧ R M z):=by
  have e:=labeled g (fun a=>labeled g (fun b=>labeled g (fun c=>labeled g (fun d=>
    labeled g (fun e=>labeled g (fun f=>labeled g (fun x=>labeled g (fun y=>
      h ⟨a,b,c,d,e,f,x,y⟩))))))))
  apply e.mono
  rintro z _ ⟨M,m,u⟩
  simp only [Motor.script8,List.forall_mem_cons] at m
  exact ⟨_,m.1,_,m.2.1,_,m.2.2.1,_,m.2.2.2.1,_,m.2.2.2.2.1,_,m.2.2.2.2.2.1,
    _,m.2.2.2.2.2.2.1,_,m.2.2.2.2.2.2.2.1,u⟩

theorem table (g:Library S) (l:List I) {R:(I→K)→(Nat→V)→Prop}
    (h:∀f,Fog A t pay (R f)) (ext:∀f f':I→K,(∀i∈l,f i=f' i)→∀z,R f z→R f' z):
    Fog A t pay (fun z=>∃f,(∀i∈l,S (f i)) ∧ R f z):=by
  induction l generalizing R with
  | nil=>
    apply (h (fun _=>0)).mono
    rintro z _ ⟨f,_,m⟩
    exact ext f _ (by simp) z m
  | cons i l ih=>
    let set:=fun (x:K) (f:I→K) (j:I)=>if j=i then x else f j
    have test (x:K):Fog A t pay (fun z=>∃f,(∀j∈l,S (f j)) ∧ R (set x f) z):=by
      apply ih (R:=fun f=>R (set x f)) (fun f=>h _)
      intro f f' a
      apply ext
      intro j m
      by_cases e:j=i
      · simp [set,e]
      simp [set,e,a j ((List.mem_cons.mp m).resolve_left e)]
    apply (labeled g test).mono
    rintro z _ ⟨f,m,p⟩
    refine ⟨f i,m i (.head _),f,fun j b=>m j (.tail i b),?_⟩
    exact ext f _ (by intro j _;unfold set;split <;>grind) z p

theorem loose (g:Library S) {l:(Nat→V)→List K} (p:∀z,(l z).length=k)
    (h:∀n (f:ChartCoef K),(∃i∈ilist n k,f i≠0)→Fog A t pay (fun z=>script n f (l z)=0)):
    Fog A t pay (fun z=>¬Untied S (l z)):=by
  let r:=fun (n:Nat) (f:ChartCoef K) (z:Nat→V)=>(∃i∈ilist n k,f i≠0) ∧ script n f (l z)=0
  have a (n:Nat):Fog A t pay (fun z=>∃f,(∀i∈ilist n k,S (f i)) ∧ r n f z):=by
    apply table g (ilist n k) (R:=r n)
    · intro f
      by_cases e:∃i∈ilist n k,f i≠0
      · exact (h n f e).mono (fun _ _ w=>w.2)
      exact (empty A t pay).mono (fun _ _ w=>e w.1)
    rintro f f' q z ⟨⟨i,b,v⟩,e⟩
    refine ⟨⟨_,b,by rw [←q i b];exact v⟩,?_⟩
    have s:script n (fun i=>f i-f' i) (l z)=0:=by
      apply script_zero
      rw [p z]
      intro i u;rw [q i u];grind
    rw [script_sub,e] at s
    grind
  apply (sequence a).mono
  intro z _ u
  apply Classical.byContradiction
  intro x
  apply u
  intro n f v e i m
  rw [p z] at m v
  exact Classical.byContradiction (fun w=>x ⟨n,f,v,⟨i,m,w⟩,e⟩)

end Fog
end Ridge
end
end Aperture101.Motion

import ApertureAspect101
/- Transfer every pinned two-jet equation through a fixed finite chart. -/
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


open Array101.Bird (Travel still)
variable {s:List V} {T₀:Nat→K→Prop} {p:V} {J:Nat→V→Jet K}

def Fasten (f:K→Prop) (g h:V→K) (p:V) := f (g p) ∧ f (h p)

def Brace (T:K→Prop) (s:List V) (g h:V→K) (J:V→Jet K) (k:Nat):=
  ∀i∈s,(Fasten T g h i→still J i) ∧
    (still J i→Budget T (Gen T [g i,h i]) k)

def active (P:Jet K) := P.dx=0 ∧ P.dy=0

def joint (x m b a c d:K) (U:Jet K) :=
  U.dy=d*U.dx+m*x+b ∧ U.ay=d*U.ax+2*m*U.dx+a*x+c

def static (P:Jet K) := active P → P.ax=0 ∧ P.ay=0

omit [Field K] in
theorem side_imp {P Q:Nat→Prop} (h:A.p P→A.p Q) :
    A.p (fun n=>P n→Q n) := by
  rcases A.side P with p|p
  · exact A.more (h p) (fun _ x _=>x)
  exact A.more p (fun _ x i=>(x i).elim)

theorem active_iff {P:Nat→Jet K} : active (foldJet A P) ↔ A.p (fun n=>active (P n)) := by
  change (mk A (fun n=>(P n).dx)=mk A (fun _=>0) ∧
    mk A (fun n=>(P n).dy)=mk A (fun _=>0)) ↔ _
  rw [agree_iff,agree_iff]
  exact ⟨fun j=>A.both j.1 j.2,
    fun j=>⟨A.more j (fun _ h=>h.1),A.more j (fun _ h=>h.2)⟩⟩

theorem static_down {P:Nat→Jet K} (v:static (foldJet A P)) :
    A.p (fun n=>static (P n)) := by
  apply side_imp
  intro a
  have u:=v (active_iff.mpr a)
  exact A.both ((agree_iff A (fun n=>(P n).ax) (fun _=>0)).mp u.1)
    ((agree_iff A (fun n=>(P n).ay) (fun _=>0)).mp u.2)

theorem joint_down {x m b a c d:Nat→K} {P:Nat→Jet K}
    (v:joint (mk A x) (mk A m) (mk A b) (mk A a) (mk A c) (mk A d) (foldJet A P)) :
    A.p (fun n=>joint (x n) (m n) (b n) (a n) (c n) (d n) (P n)) := by
  exact A.both
    ((agree_iff A (fun n=>(P n).dy) (fun n=>d n*(P n).dx+m n*x n+b n)).mp v.1)
    ((agree_iff A (fun n=>(P n).ay) (fun n=>d n*(P n).ax+2*m n*(P n).dx+a n*x n+c n)).mp v.2)

theorem travel_down {F:V→Jet (Cloud A K)}
    (w:Travel t (lift A X) (lift₂ A Z) F) :
    A.p (fun n=>Travel t (X n) (Z n) (fun i=>unfoldJet A (F i) n)) := by
  let f:=fun n i=>unfoldJet A (F i) n
  let H:=fun (n:Nat) (e:Quad V)=>
    (∃m b a c:K,∀i:Role,joint (X n (name i e)) m b a c (Z n e).1 (f n (name i e))) ∧
    ∀i:Role,static (f n (name i e))
  suffices v:A.p (fun n=>∀e∈t,H n e) from
    A.more v (fun _ r=>⟨fun e l=>(r _ l).1,fun e l=>(r _ l).2⟩)
  apply A.every t H
  intro e he
  obtain ⟨m,b,a,c,g⟩:=w.moves e he
  let D:=fun (n:Nat) (i:Role)=>
    joint (X n (name i e)) (rep A m n) (rep A b n) (rep A a n) (rep A c n)
      (Z n e).1 (f n (name i e)) ∧ static (f n (name i e))
  have h:A.p (fun n=>∀i∈[Role.A,.B,.C,.D],D n i):=by
    apply A.every _ D
    intro i _
    apply A.both
    · apply joint_down (P:=unfoldJet A (F (name i e)))
      rw [fold_unfold,rep_eq,rep_eq,rep_eq,rep_eq]
      exact g i
    apply static_down (P:=unfoldJet A (F (name i e)))
    rw [fold_unfold]
    exact w.fixed e he i
  refine A.more h ?_
  intro n hn
  have r (i:Role):D n i:=hn _ (by cases i <;> simp)
  exact ⟨⟨rep A m n,rep A b n,rep A a n,rep A c n,fun i=>(r i).1⟩,fun i=>(r i).2⟩

def Diagram (s:List V) (t:List (Quad V)) (g h:V→K) (w':Quad V→K×K) :=
  ∀e∈t,∀i:Role,name i e∈s ∧ h (name i e)=(w' e).1*g (name i e)+(w' e).2

theorem carried (a:A.p (fun n=>Diagram s t (X n) (Y n) (Z n))) :
    Diagram s t (lift A X) (lift A Y) (lift₂ A Z) := by
  intro e he i
  obtain ⟨n,m⟩:=Ultra.exists_at a
  exact ⟨(m e he i).1,(agree_iff A (fun j=>Y j (name i e))
    (fun j=>(Z j e).1*X j (name i e)+(Z j e).2)).mpr (A.more a (fun j g=>(g _ he i).2))⟩

theorem general_jet (b:Base S) (ch:Unramified K)
    (h₀:Diagram s t g h w') :
    ∃F:V→Jet K,Travel t g w' F ∧ ∀p∈s,(Fasten S g h p→still F p) ∧
      (still F p→Dep S (g p) ∧ Dep S (h p)):=by
  let l:=Horizon.book s t g h w'
  let r:=l.filter (fun x=>decide (¬Dep S x))
  have o:∀x∈r,¬Dep S x:=by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨D,p,w⟩:=quiver ch b (show r⊆l from List.filter_sublist.subset) o
  have h₁:=Gen.base S l
  have a:∀x∈Horizon.book s t g h w',Gen S l x:=fun _ e=>Gen.has _ e
  obtain ⟨pos,dual⟩:=Horizon.listed.mp a
  refine ⟨fun i=>jet D (g i) (h i),⟨?_,?_⟩,?_⟩
  · intro e he
    refine ⟨D.fn (w' e).1,D.fn (w' e).2,D.fn (D.fn (w' e).1),D.fn (D.fn (w' e).2),?_⟩
    intro i
    exact Array101.Bird.derivative D h₁ (dual e he).1 (dual e he).2
      (pos _ (h₀ e he i).1).1 (h₀ e he i).2
  · intro e he i
    simp only [Array101.Bird.still,jet]
    rintro ⟨a,g⟩
    rw [a,g,D.zero h₁];simp
  intro i hi
  have v (x:K) (m:x∈l) (z:D.fn x=0):Dep S x:=by
    exact Classical.byContradiction (fun u=>w x (List.mem_filter.mpr ⟨m,decide_eq_true u⟩) z)
  have a₀:∀x∈Horizon.book s t g h w',x∈l:=fun _ e=>e
  have h₂:=(Horizon.listed.mp a₀).1 i hi
  exact ⟨fun a=>⟨p _ a.1,p _ a.2⟩,fun u=>⟨v _ h₂.1 u.1,v _ h₂.2 u.2⟩⟩

theorem descent_jet (ch:Unramified K) (u:∀n,Base (T₀ n))
    (a:A.p (fun n=>Diagram s t (X n) (Y n) (Z n))) :
    A.p (fun n=>∃J:V→Jet K,Travel t (X n) (Z n) J ∧ Brace (T₀ n) s (X n) (Y n) J n) := by
  obtain ⟨F,h,r⟩:=general_jet (along_closed A u) (ch.cloud A) (carried a)
  let f:=fun n i=>unfoldJet A (F i) n
  suffices g:A.p (fun n=>Brace (T₀ n) s (X n) (Y n) (f n) n) from
    A.more (A.both (travel_down h) g) (fun n m=>⟨f n,m⟩)
  apply A.every s (fun n i=>(Fasten (T₀ n) (X n) (Y n) i→still (f n) i) ∧
    (still (f n) i→Budget (T₀ n) (Gen (T₀ n) [X n i,Y n i]) n))
  intro i hi
  have v:still F i ↔ A.p (fun n=>still (f n) i):=by
    have d:=active_iff (A:=A) (P:=unfoldJet A (F i))
    rw [fold_unfold] at d
    exact d
  apply A.both
  · apply side_imp
    intro h₀
    exact v.mp ((r i hi).1 ⟨along_mk.mpr (A.more h₀ (fun _ e=>e.1)),
      along_mk.mpr (A.more h₀ (fun _ e=>e.2))⟩)
  apply side_imp
  intro h₀
  obtain ⟨d,j⟩:=(r i hi).2 (v.mpr h₀)
  exact bounded_along u d j

end
end Aperture101.Motion

import AperturePrincipal101
import ApertureObservatory101
import PalmPatch101
/- Closed bounded chart and its actual angular avoidance certificate. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {A:Ultra}
variable {r:K} {V:Type} {L:Nat→List K} {v:Role→K}
open Array101.Abel.Palette Array101.Hol.Physical Array101.Abel

def realBox (P Q:Form K) (a b c d r:K) : Relation K :=
  fun u v w t => Box r (u-a) ∧ Box r (v-b) ∧ Box r (w-c) ∧ Box r (t-d) ∧
    P.at3 u v w=0 ∧ Q.at3 w t u=0

theorem box_limit {u:Nat→K} (h:Follows free u x) (s:∀n,Box r (u n-a)) :
    Box r (x-a) := by
  have k:=h.sub (Follows.fixed free a)
  exact ⟨compare_limit (Follows.fixed free _) k (free.all fun n=>(s n).1),
    compare_limit k (Follows.fixed free _) (free.all fun n=>(s n).2)⟩

theorem form_limit {u v w:Nat→K} (u₀:Follows free u x) (v₀:Follows free v y)
    (w₀:Follows free w z) (p:∀n,P.at3 (u n) (v n) (w n)=0) : P.at3 x y z=0 := by
  have e:Follows free (fun n=>P.at3 (u n) (v n) (w n)) (P.at3 x y z):=by
    apply Form.cont (u:=vars x y z) (a:=fun n=>vars (u n) (v n) (w n))
    intro i;cases i;exact u₀;exact v₀;exact w₀
  exact same_limit e (Follows.fixed free 0) (Germ.right _ _ _ p)

theorem actual (cp:Supremum K) (P Q:Form K) (a b c d r:K) :
    ExactRegion (realBox P Q a b c d r) := by
  intro x y z t h
  let H:=realBox P Q a b c d r
  have m (n:Nat) : ∃U:K×K×K×K,H U.1 U.2.1 U.2.2.1 U.2.2.2 ∧
      Box (tiny K n) (U.1-x) ∧ Box (tiny K n) (U.2.1-y) ∧
      Box (tiny K n) (U.2.2.1-z) ∧ Box (tiny K n) (U.2.2.2-t) := by
    obtain ⟨i,j,k,l,p,s,q,v,w⟩:=h _ (tiny_pos K n)
    refine ⟨(i,j,k,l),p,?_⟩
    dsimp only
    unfold Box at *
    grind
  let U:=fun n=>choose (m n)
  have c₁:Follows free (fun n=>(U n).1) x:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.1))
  have c₂:Follows free (fun n=>(U n).2.1) y:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.2.1))
  have c₃:Follows free (fun n=>(U n).2.2.1) z:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.2.2.1))
  have c₄:Follows free (fun n=>(U n).2.2.2) t:=convergent (tiny_close free cp (fun n=>(choose_spec (m n)).2.2.2.2))
  have k (n:Nat) : H (U n).1 (U n).2.1 (U n).2.2.1 (U n).2.2.2:=(choose_spec (m n)).1
  exact ⟨box_limit c₁ (fun n=>(k n).1),box_limit c₂ (fun n=>(k n).2.1),
    box_limit c₃ (fun n=>(k n).2.2.1),box_limit c₄ (fun n=>(k n).2.2.2.1),
    form_limit c₁ c₂ c₃ (fun n=>(k n).2.2.2.2.1),form_limit c₃ c₄ c₁ (fun n=>(k n).2.2.2.2.2)⟩

theorem covers (cp:Supremum K) (b:Base S) (h:0<r) (x:K) :
    ∃a:K,S a ∧ Box r (x-a) := by
  obtain ⟨a,m,p,q⟩:=between cp b (show x-r<x by grind)
  exact ⟨a,m,by unfold Box;grind⟩

theorem lens (cp:Supremum K) (law:NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (s:Base S) (i:Free S [x,y]) (j:Free S [y,z]) (k:Free S [z,x]) (l:Free S [z,t])
    (p:Dep (Gen S [x,y]) z) (q:Dep (Gen S [z,t]) x) :
    ∃P Q:Form K, Defined S P ∧ Defined S Q ∧
    ∃a b c d r:K,S a ∧ S b ∧ S c ∧ S d ∧ S r ∧
      realBox P Q a b c d r x y z t ∧ Avoid V (Hood (realBox P Q a b c d r)) := by
  obtain ⟨P,h,u,z₁,z₂,z₃,pr⟩:=principal_equation cp s i j k p
  obtain ⟨_,Q,w⟩:=minimal s (of_dep cp s q)
  obtain ⟨δ,d₀,e⟩:=Form.duet cp law bar cg s.zero s.one h u z₁ z₂ z₃ pr (w.regular_z s cp l)
  obtain ⟨ε,ep,eq⟩:=scale_down (w:=2) (by grind) d₀
  obtain ⟨r,r₀,rp,rr⟩:=infinitesimal cp s ep
  obtain ⟨a,a₀,fa⟩:=covers cp s rp x
  obtain ⟨b,b₀,fb⟩:=covers cp s rp y
  obtain ⟨c,c₀,fc⟩:=covers cp s rp z
  obtain ⟨d,d₀,fd⟩:=covers cp s rp t
  refine ⟨P,Q,h,w.legal,a,b,c,d,r,a₀,b₀,c₀,d₀,r₀,⟨fa,fb,fc,fd,u,w.root⟩,e _ ?_⟩
  intro α β γ κ p
  obtain ⟨h₁,h₂,h₃,h₄,f,g⟩:=near_focus (actual cp _ _ _ _ _ _ _) p
  refine ⟨?_,?_,?_,?_,f,g⟩ <;> unfold Box at * <;> grind
end
end Aperture101.Sundial

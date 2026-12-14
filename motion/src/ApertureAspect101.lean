import ApertureMarina101
/- A bounded degree on an arbitrary varying coefficient ultrapower descends to one common finite cost. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {A:Ultra} {T₀:Nat→K→Prop} {g h:Nat→K} {z':Cloud A K}

def along (A:Ultra) (T₀:Nat→K→Prop) (t:Cloud A K):Prop:=
  A.p fun n=>T₀ n (rep A t n)

omit [Field K] in
theorem along_mk : along A T₀ (mk A g) ↔ A.p (fun n=>T₀ n (g n)) := by
  have p:=(agree_iff A _ _).mp (rep_eq A (mk A g))
  exact ⟨fun a=>A.more (A.both a p) (fun n h=>h.2 ▸ h.1),
    fun a=>A.more (A.both a p) (fun n h=>h.2.symm ▸ h.1)⟩

theorem along_closed (A:Ultra) (u:∀n,Base (T₀ n)) : Base (along A T₀) := by
  refine ⟨along_mk (g:=fun _=>0) |>.mpr (A.all (fun n=>(u n).zero)),
    along_mk (g:=fun _=>1) |>.mpr (A.all (fun n=>(u n).one)),?_,?_,?_⟩
  · intro x y hx hy
    have j:=along_mk (A:=A) (T₀:=T₀) (g:=fun n=>rep A x n-rep A y n) |>.mpr
      (A.more (A.both hx hy) (fun n h=>(u n).sub h.1 h.2))
    change along A T₀ (mk A (rep A x)-mk A (rep A y)) at j
    rwa [rep_eq,rep_eq] at j
  · intro x y hx hy
    have j:=along_mk (A:=A) (T₀:=T₀) (g:=fun n=>rep A x n*rep A y n) |>.mpr
      (A.more (A.both hx hy) (fun n h=>(u n).mul h.1 h.2))
    change along A T₀ (mk A (rep A x)*mk A (rep A y)) at j
    rwa [rep_eq,rep_eq] at j
  intro x hx nx
  have z:=(diff_iff A (rep A x) (fun _=>0)).mp (by rw [rep_eq];exact nx)
  have j:=along_mk (A:=A) (T₀:=T₀) (g:=fun n=>(rep A x n)⁻¹) |>.mpr
    (A.more (A.both hx z) (fun n h=>(u n).inv h.1 h.2))
  change along A T₀ (mk A (rep A x))⁻¹ at j
  rwa [rep_eq] at j

theorem spans_step {b:List (Cloud A K)} {L:Nat→List K}
    (sub:∀z∈b,A.p (fun n=>Span (T₀ n) (L n) (rep A z n)))
    (a:Span (along A T₀) b z') :
    A.p (fun n=>Span (T₀ n) (L n) (rep A z' n)) := by
  induction a with
  | zero=>
    have p:=(agree_iff A _ (fun _=>(0:K))).mp (rep_eq A 0)
    exact A.more p (fun n h=>h.symm ▸ (Span.zero:Span (T₀ n) (L n) 0))
  | use h=>exact sub _ h
  | @sub x y _ _ i j=>
    have p:=(agree_iff A (rep A (x-y)) (fun n=>rep A x n-rep A y n)).mp
      (show mk A (rep A (x-y))=mk A (rep A x)-mk A (rep A y) by rw [rep_eq,rep_eq,rep_eq])
    exact A.more (A.both p (A.both i j)) (fun n h=>by rw [h.1];exact .sub h.2.1 h.2.2)
  | @smul x y h _ j=>
    have p:=(agree_iff A (rep A (y*x)) (fun n=>rep A y n*rep A x n)).mp
      (show mk A (rep A (y*x))=mk A (rep A y)*mk A (rep A x) by rw [rep_eq,rep_eq,rep_eq])
    exact A.more (A.both p (A.both h j)) (fun n h=>by rw [h.1];exact .smul h.2.1 h.2.2)

theorem powers_step (a:Span (along A T₀) (powers (mk A g) m) (mk A g^m)) :
    A.p (fun n=>Span (T₀ n) (powers (g n) m) (g n^m)) := by
  have f (i:Nat):= (agree_iff A (rep A (mk A g^i)) (fun n=>g n^i)).mp
    (rep_eq A (mk A g^i))
  have v:=spans_step (L:=fun n=>powers (g n) m) (by
    intro z h
    obtain ⟨i,b,rfl⟩:=powers_in.mp h
    exact A.more (f i) (fun n h=>.use (powers_in.mpr ⟨i,b,h⟩))) a
  exact A.more (A.both (f m) v) (fun n h=>by rw [←h.1];exact h.2)

theorem bounded_along (u:∀n,Base (T₀ n)) (a:Dep (along A T₀) (mk A g))
    (b:Dep (along A T₀) (mk A h)) :
    A.p (fun n=>Budget (T₀ n) (Gen (T₀ n) [g n,h n]) n) := by
  obtain ⟨m,x⟩:=a
  obtain ⟨k,y⟩:=b
  have f:A.p (fun n=>m*k≤n):=A.tails ⟨_,fun _ e=>e⟩
  exact A.more (A.both f (A.both (powers_step x) (powers_step y))) (fun n e=>
    ((Budget.pow (u n) e.2.1).pair e.2.2).more e.1)

end
end Aperture101.Motion

import ApertureQuarry101
/- In a dense ultrafilter event a marked pair can be resampled with its first role frozen boardwise. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

namespace Deck
variable {L:Deck V}

def uncode (L:Deck V) (i:Nat):Nat×Quad V:=
  if z:∃p:Nat×Quad V,p.2∈L.t p.1 ∧ L.code p.1 p.2=i then z.choose else
    let x:=(L.s 0).head (List.ne_nil_of_length_pos (L.dec 0))
    (0,⟨x,x,x,x⟩)

theorem recover (L:Deck V) (n:Nat) (e:Quad V) (h:e∈L.t n):L.uncode (L.code n e)=(n,e):=by
  have z:∃p:Nat×Quad V,p.2∈L.t p.1 ∧ L.code p.1 p.2=L.code n e:=⟨(n,e),h,rfl⟩
  rw [uncode,dif_pos z]
  have q:=code_inj z.choose_spec.1 h z.choose_spec.2
  exact Prod.ext q.1 q.2

def board (L:Deck V) (i:Nat):Nat:=(L.uncode i).1
def row (L:Deck V) (i:Nat):Quad V:=(L.uncode i).2
def slot (L:Deck V) (o:Role) (i:Nat):V:=name o (L.row i)

theorem Thick.runs (w:L.Thick A) (h:∀n,∀e∈L.t n,P (L.code n e)):A.p P:=by
  apply w
  intro D
  exact ⟨0,fun n _=>by
    rw [mass_zero (P:=fun i=>¬P i) (fun k e m t=>t (h k e m)) n,Nat.mul_zero]
    exact Nat.pow_pos (by have:=L.dec n;omega)⟩

theorem Thick.rows (w:L.Thick A):A.p (fun n=>L.row n∈L.t (L.board n)):=by
  apply w.runs
  intro n e h
  simpa only [row,board,L.recover n e h] using h

theorem Thick.frequently (w:L.Thick A) (h:A.p P):
    ∃D:Nat,∀N:Nat,∃n,N≤n ∧ (L.s n).length^2≤D*L.mass P n:=by
  have f:=w.large h
  apply Classical.byContradiction;intro t
  apply f;intro D
  have v:=Classical.not_forall.mp (fun h=>t ⟨D,h⟩)
  obtain ⟨N,g⟩:=v
  exact ⟨N,fun n e=>Nat.lt_of_not_ge (fun r=>g ⟨n,e,r⟩)⟩

def fork (L:Deck V) (P:Nat→Prop) (i j:Role) (p:Nat→V) (n:Nat):Prop:=
  P n ∧ ∃m,P m ∧ L.board n=L.board m ∧ L.slot j n=L.slot j m ∧ L.slot i m=p (L.board m)

theorem branch {i j:Role} (d:i≠j) (D:Nat) (L:Deck V) (P:Nat→Prop) (n:Nat):
    ∃x:V,∀p:Nat→V,p n=x→ (L.s n).length^2≤D*L.mass P n→
      (L.s n).length^2≤2*D*D*L.mass (L.fork P i j p) n:=by
  by_cases ok:(L.s n).length^2≤D*L.mass P n
  · let l:=Net.part (L.t n) (fun e=>P (L.code n e))
    have sub:l.Sublist (L.t n):=List.filter_sublist
    have q:0<(L.s n).length:=by have:=L.dec n;omega
    let g (x:V) (e:Quad V):Prop:=∃f∈l,name i f=x ∧ name j e=name j f
    have v:(L.s n).length*(L.s n).length≤D*l.length:=by
      rw [Nat.pow_two] at ok;exact ok
    obtain ⟨x,_,bill⟩:=((L.link n i j d).thin sub.subset).dense (L.nd n)
      ((L.marks n).sublist sub) q v g (fun e _ f u m=>.inl ⟨f,u,rfl,m⟩)
    refine ⟨x,?_⟩
    intro p hp _
    rw [Nat.pow_two]
    refine Nat.le_trans bill (Nat.mul_le_mul_left _ ?_)
    apply List.Nodup.length_le_of_subset ((L.marks n).sublist (show
      (Net.part l (g x)).Sublist (L.t n) from List.filter_sublist.trans sub))
    intro e me
    obtain ⟨u,⟨f,hf,m,t⟩⟩:=Net.mem.mp me
    obtain ⟨e₀,e₁⟩:=Net.mem.mp u
    obtain ⟨f₀,f₁⟩:=Net.mem.mp hf
    apply Array101.Abel.selected.mpr
    refine ⟨e₀,e₁,L.code n f,f₁,?_⟩
    simp only [board,slot,row,L.recover n e e₀,L.recover n f f₀,hp,m,t,and_self]
  exact ⟨L.slot i n,fun _ _ h=>(ok h).elim⟩

theorem Thick.rebase (w:L.Thick A) (h:A.p P) {i j:Role} (d:i≠j):
    ∃(B:Ultra) (σ:Nat→Nat) (p:Nat→V),L.Thick B ∧ B.p P ∧ B.p (fun n=>
      P (σ n) ∧ L.board n=L.board (σ n) ∧ L.slot j n=L.slot j (σ n) ∧
        L.slot i (σ n)=p (L.board (σ n))) :=by
  obtain ⟨D,y⟩:=w.frequently h
  let p:Nat→V:=fun n=>(branch d D L P n).choose
  have alive:¬L.Rare (L.fork P i j p):=by
    intro no
    obtain ⟨N,b⟩:=no (2*D*D)
    obtain ⟨n,n₀,g⟩:=y N
    exact Nat.not_lt_of_le ((branch d D L P n).choose_spec p rfl g) (b n n₀)
  obtain ⟨B,u,atB⟩:=Thick.focus alive
  let σ(n:Nat):Nat:=if z:L.fork P i j p n then z.2.choose else n
  refine ⟨B,σ,p,u,B.more atB (fun _ z=>z.1),B.more atB ?_⟩
  intro n m
  rw [show σ n=m.2.choose by simp [σ,m]]
  exact m.2.choose_spec

end Deck
end Census

end
end Aperture101.Motion

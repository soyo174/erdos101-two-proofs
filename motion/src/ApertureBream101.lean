import ApertureOpal101
/- A dense family avoiding its packet event cannot exist; remove the bounded-neighbourhood qualification. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Array101.Wave (Strong)
variable {σ:List V} {B:List (Quad V)} {X' Y':Nat→V→K} {W':Nat→Quad V→K×K}
  {F:Nat→ChartCoef K} {e':Quad V}

theorem counted {U:Type} (r:List U) (P Q W:U→Prop) (h:∀i,P i→Q i∨W i):
    count r P≤count r Q+count r W:=by
  induction r with
  | nil=>exact Nat.le_refl _
  | cons a l ih=>
    simp only [count,List.filter_cons] at *
    split <;> split <;> split <;> grind

theorem dilute {U:Type} {R₀:List U} {P Q W:U→Prop} {d l:Nat}
    (q:2*d*count R₀ Q<l) (w:2*d*count R₀ W<l) (h:∀i,P i→Q i∨W i):d*count R₀ P<l:=by
  have v:=Nat.mul_le_mul_left d (counted R₀ P Q W h)
  rw [Nat.mul_add] at v
  rw [Nat.mul_assoc] at q w
  omega

theorem chart_thin (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (B m:Nat) (bp:0<B):Thin (V:=V) R B (Chart m):=by
  let D:=2*B
  have hp:0<D:=by unfold D;omega
  let r:=6144*D
  have hr:0<r:=by unfold r;omega
  obtain ⟨N,h⟩:=packet_thin law cg bar cp R r
  let j:=24*D*(2*r*(N+1))+16
  obtain ⟨M,m₀,forbid⟩:=h (16*j) m D
  refine ⟨M+j,by omega,?_⟩
  intro s t x y w v g σ z
  let P:=Packet R m r N (16*j) x y w σ z
  let Q:=Chart m x y w σ z
  let H:=moving σ x
  apply dilute (W:=fun e=>H e ∧ Q e ∧ ¬P e) (forbid (by omega) g σ z) _
    (fun e h=>by by_cases d:P e;exact .inl ⟨h.1,d⟩;exact .inr ⟨h.1,h.2,d⟩)
  let l:=Array101.Hol.select t (fun e=>H e ∧ Q e ∧ ¬P e)
  have o:l.Sublist t:=List.filter_sublist
  have a:=g.restrict o
  apply Nat.lt_of_not_ge
  intro big
  have base:s.length^2≤D*l.length:=big
  obtain ⟨u,F,iv,iF,y₀,th,v₀,v₁,v₂⟩:=cg.pick a.gr a.th a.sh base
    (show 16≤j by unfold j;omega) (by omega)
  have m₁:=Array101.Lark.size_bound (show 0<24*D by omega) v₁
  have v₃:2*r*(N+1)≤u.length:=Nat.le_of_mul_le_mul_left
    (show 24*D*(2*r*(N+1))≤24*D*u.length by unfold j at m₁;omega) (by omega)
  have a':Raw u F x y w R:=⟨y₀,th,fun _ h=>a.sh _ (iF.subset h),
    fun _ h _ j=>a.gp _ (iF.subset h) _ (iF.subset j),fun _ h=>a.bx _ (iv.subset h)⟩
  have vp:0<u.length:=Nat.lt_of_lt_of_le
    (Nat.mul_pos (show 0<2*r by omega) (Nat.succ_pos _)) v₃
  obtain ⟨u',i,F',j₀,c,hv,mv,g'⟩:=Array101.Wave.strong (d:=r) a' vp v₂
  have low:N+1≤u'.length:=Nat.le_of_mul_le_mul_left (Nat.le_trans v₃ hv) (by omega)
  have step(e)(v:e∈F'):Q e ∧ ¬P e:=(select_in (iF.subset (j₀.subset v))).2.2
  obtain ⟨e,he⟩:=List.exists_mem_of_length_pos
    (show 0<F'.length from Nat.pos_of_mul_pos_left
      (Nat.lt_of_lt_of_le (Nat.pow_pos (show 0<u'.length by omega)) mv))
  exact (step _ he).2 ⟨u',F',he,c,g',mv,by omega,Nat.le_trans i.length_le v₀,
    fun _ u=>(step _ u).1⟩


/-- No common seven-variable polynomial of bounded multidegree can vanish on a
positive fraction of all potential rows whose own cross-ratio is moving.
Coefficients and the ordinary derivation are allowed to vary with the board. -/
theorem finite_seven (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (B m:Nat):Thin (V:=V) R B (Draw m):=by
  by_cases hp:0<B
  case neg =>
    refine ⟨1,Nat.zero_lt_one,?_⟩
    intro s t x y w n _ D f
    rw [show B=0 by omega,Nat.zero_mul]
    exact Nat.pow_pos n
  obtain ⟨N,v,h⟩:=chart_thin law cg bar cp R (2*B) m (by omega)
  obtain ⟨M,_,j⟩:=sparse_row law cg bar cp R (2*B) 0 m
  refine ⟨N+M,by omega,?_⟩
  intro s t x y w l g D f
  by_cases a:Census.Active m 7 f
  case neg =>
    have z:count t (fun e=>moving D x e ∧ Draw m x y w D f e)≤count t (fun _=>False):=
      count_mono _ (fun _ _ j=>a j.2.1)
    have u (w:List (Quad V)):count w (fun _=>False)=0:=by
      induction w with
      | nil=>rfl
      | cons a l ih=>simp only [count,List.filter_cons] at *;simp
    rw [u] at z
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  obtain ⟨i,e,p⟩:=a
  obtain ⟨o,q,t₀,r,rfl⟩:=in_ilist.mp e
  obtain ⟨k,b,u,d,rfl⟩:=in_ilist.mp r
  let z:ChartCoef K:=fun i=>f (o::k::i)
  apply dilute (h (by omega) g D f) (j g (by omega) m (Nat.le_refl _) z ⟨u,d,p⟩)
  intro a r
  by_cases n:script m z (row5 0 x w a)=0
  · exact .inr n
  exact .inl ⟨r.1,r.2.2,o,q,k,b,n⟩

end Pendulum

end
end Aperture101.Motion

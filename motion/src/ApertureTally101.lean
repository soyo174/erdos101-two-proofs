import ApertureMarigold101
/- Finite greedy four-colour alternative, with absolute density retention. -/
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

open Array101.Hol.Physical (Cages ordClear interval_bound intervalA sides calibrated revisit_eq unscaled_report)
open CapBall101 (convert)
variable {M₁ M₂ M₃:Nat→Quad V→K} {a₁ a₂ a₃:V→K} {g₁ g₂ g₃:Quad V→K} {L₃:List (Quad V→Prop)}
  {Lw:K} {η:K}

open Array101.Abel Array101.Abel.Palette
variable {θ:Role→K} {α:Nat→Role→K} {S:K→Prop} {L:Nat→List K} {i₀ i₁ i₂:Nat}

variable {M₀:Index3→K} {C₀:Nat→Index3→K}

variable {M' : Index3→Quad V→K}

variable {p':Role} {r₀:Trio} {σ:Role→Trio}

variable {G₃:Index3→K→K→K}

def uncovered {Z₀:Type} (b:Z₀→Quad V→Prop) (l:List Z₀) (e:Quad V):=
  ¬∃a∈l,b a e

theorem sweep {Z₀:Type} {b:Z₀→Quad V→Prop} (tp:0<t.length) (q:0<Q)
    (h:∀v:List (Quad V),v.Sublist t→t.length≤8*v.length→∃a:Z₀,v.length≤Q*count v (b a)):
    ∃l:List Z₀,l.length≤8*Q ∧ 8*count t (uncovered b l)<t.length:=by
  apply Classical.byContradiction
  intro f
  have g (j:Nat) (u:j≤8*Q) :
      ∃l:List Z₀,l.length=j ∧ j*t.length+8*Q*count t (uncovered b l)≤8*Q*t.length:=by
    induction j with
    | zero=>
      refine ⟨[],rfl,?_⟩
      rw [Nat.zero_mul,Nat.zero_add]
      exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)
    | succ j ih=>
      obtain ⟨l,len,y⟩:=ih (by omega)
      let v:=part t (uncovered b l)
      have z:t.length≤8*v.length:=
        Nat.le_of_not_lt fun a=>f ⟨l,by omega,a⟩
      obtain ⟨a,lw⟩:=h v List.filter_sublist z
      have r:part v (fun e=>¬b a e)=part t (uncovered b (a::l)):=by
        unfold v Net.part
        rw [List.filter_filter]
        congr 1
        funext e
        simp [uncovered]
      have w₀:=Net.balance v (b a)
      rw [r] at w₀
      change count v (b a)+count t (uncovered b (a::l))=count t (uncovered b l) at w₀
      have u₀:=congrArg (fun m=>8*Q*m) w₀
      rw [Nat.mul_add] at u₀
      have s₀:=Nat.mul_le_mul_left 8 lw
      rw [←Nat.mul_assoc] at s₀
      refine ⟨a::l,by simp [len],?_⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨l,j,c⟩:=g (8*Q) (Nat.le_refl _)
  have m:0<8*Q:=by omega
  have n:count t (uncovered b l)=0:=Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
      (b:=0) (by rw [Nat.mul_zero];omega) m)
  exact f ⟨l,by omega,by omega⟩

def quads {Z₀:Type} (L:Role→List Z₀):List (Role→Z₀):=
  (pairs (pairs (L .A) (L .B)) (pairs (L .C) (L .D))).map fun i p=>match p with
    | .A=>i.1.1
    | .B=>i.1.2
    | .C=>i.2.1
    | .D=>i.2.2

theorem quads_mem {Z₀:Type} {L:Role→List Z₀} {σ:Role→Z₀} (h:∀p,σ p∈L p):
    σ∈quads L:=by
  refine List.mem_map.mpr ⟨_,pair_in (pair_in (h .A) (h .B)) (pair_in (h .C) (h .D)),?_⟩
  funext p
  cases p <;> rfl

theorem quads_len {Z₀:Type} {L:Role→List Z₀} (h:∀p,(L p).length≤Q):
    (quads L).length≤Q^4:=by
  rw [quads,List.length_map,Net.prod_len,Net.prod_len,Net.prod_len,
      show Q^4=(Q*Q)*(Q*Q) by grind]
  exact Nat.mul_le_mul (Nat.mul_le_mul (h .A) (h .B)) (Nat.mul_le_mul (h .C) (h .D))

theorem choose_triple {Z₀:Type} {b:Role→Z₀→Quad V→Prop} (tp:0<t.length) (nd:t.Nodup) (q:0<Q)
    (sp:∀σ:Role→Z₀,(3*(8*Q)^4)*count t (fun e=>∀p,b p (σ p) e)<t.length):
    ∃p:Role,∃v:List (Quad V),v.Sublist t ∧ t.length≤8*v.length ∧
      ∀a:Z₀,Q*count v (b p a)<v.length:=by
  apply Classical.byContradiction
  intro f
  have u(p:Role):∃l:List Z₀,l.length≤8*Q ∧ 8*count t (uncovered (b p) l)<t.length:=by
    apply sweep tp q
    intro v s l
    apply Classical.byContradiction
    exact fun k=>f ⟨p,v,s,l,fun a=>Nat.lt_of_not_ge fun m=>k ⟨a,m⟩⟩
  obtain ⟨L,w⟩:=Classical.axiomOfChoice u
  let F:=fun p=>uncovered (b p) (L p)
  let E:=fun e=>∃p∈roster,F p e
  let v:=part t fun e=>¬E e
  have l:8*count t E≤roster.length*t.length:=
    collect (b:=F) (v:=part t E) (fun i _=>Nat.le_of_lt (w i).2)
      (fun _ h=>(mem.mp h).2) List.filter_sublist nd
  rw [show roster.length=4 from rfl] at l
  have m₀(e:Quad V) (he:e∈v):∃σ∈quads L,∀p,b p (σ p) e:=by
    have g:∀p,∃a∈L p,b p a e:=fun p=>Classical.byContradiction fun h=>
      (mem.mp he).2 ⟨p,all_names p,h⟩
    obtain ⟨σ,g⟩:=Classical.axiomOfChoice g
    exact ⟨σ,quads_mem (fun p=>(g p).1),fun p=>(g p).2⟩
  have m:=Nat.le_trans (collect (v:=v) (b:=fun σ e=>∀p,b p (σ p) e) (fun a _=>Nat.le_of_lt (sp a))
      m₀ List.filter_sublist nd) (Nat.mul_le_mul_right _ (quads_len (fun p=>(w p).1)))
  rw [Nat.mul_comm 3,Nat.mul_assoc] at m
  have p₀:0<(8*Q)^4:=Nat.pow_pos (by omega)
  have hh:=Nat.le_of_mul_le_mul_left m p₀
  have u₀:count t E+v.length=t.length:=Net.balance t E
  omega

end
end Aperture101.Glint

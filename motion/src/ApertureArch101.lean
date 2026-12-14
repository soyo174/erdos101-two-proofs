import ApertureDelta101
/- Prescribing just the infinitesimal direction component of a dual projectivity on a dense pool determines the velocity field. -/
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

variable {J B:Nat} {P₀:Diff T} {M:Motor K}

def ordered (M:Motor K) (P:Diff T) (W:Quad V→K×K) (e:Quad V):Prop:=
  P.fn (W e).1=M.m₀ (W e).1 (W e).2

theorem chain (r:Raw σ E X Y W R) (b:Base T) (g:∀p∈σ,T (X p) ∧ T (Y p))
    (P:Diff T) (e:Quad V) (he:e∈E) (i:Role):
    P.fn (Y (name i e))=(W e).1*P.fn (X (name i e))+P.fn (W e).1*X (name i e)+P.fn (W e).2:=by
  have r₀:=ground_of r b g e he
  have t:=(g _ (designate r.gr i _ he)).1
  rw [r.sh _ he _ (chosen i e),P.add b (b.mul r₀.1 t) r₀.2,P.mul r₀.1 t];grind

theorem onset (r:Raw σ E X Y W R) (b:Base T) (g:∀p∈σ,T (X p) ∧ T (Y p))
    (f:∀e∈E,ordered M P₀ W e):
    Redraw E W (fun i=>P₀.fn (X i)-M.X (X i) (Y i))
      (fun i=>P₀.fn (Y i)-M.Y (X i) (Y i))
      (fun e=>P₀.fn (W e).2-M.b₀ (W e).1 (W e).2):=by
  intro e he i
  have h:=chain r b g P₀ e he i
  have w:=M.first (r.sh _ he _ (chosen i e))
  have z:=f e he
  unfold ordered at z
  rw [z] at h
  dsimp only
  grind

theorem matching (r:Raw σ E X Y W R) (b:Base T) (g:∀p∈σ,T (X p) ∧ T (Y p))
    (f:∀e∈E,ordered M P₀ W e) (j:Settled σ E X Y W):
    ∃a b c:K,∀p∈σ,tangentSet (M.change b c a 0 0 1) P₀ X Y p:=by
  obtain ⟨a,v,c,h⟩:=j (onset r b g f)
  refine ⟨a,v,c,?_⟩
  intro p hp
  have z:=h p hp
  have k:=M.change_apply v c a 0 0 1 (X p) (Y p)
  unfold tangentSet
  dsimp only at z
  rw [k.1,k.2];grind

theorem direction_at (r:Raw σ E X Y W R) (b:Base T) (g:∀p∈σ,T (X p) ∧ T (Y p))
    (f:∀p∈σ,tangentSet M P₀ X Y p):
    ∀e∈E,ordered M P₀ W e ∧ P₀.fn (W e).2=M.b₀ (W e).1 (W e).2:=by
  intro e he
  unfold ordered
  apply dual_single r he
  intro i
  have z:=chain r b g P₀ e he i
  have t:=M.first (r.sh _ he _ (chosen i e))
  have y:=f _ (designate r.gr i e he)
  rw [y.1,y.2] at z
  grind

theorem spread (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (J:Nat) (bp:0<B):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y:V→K}
      {W:Quad V→K×K} {T:K→Prop} {P₀:Diff T} {M:Motor K},
      N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      Base T→(∀p∈σ,T (X p) ∧ T (Y p))→σ.length^2≤B*count E (ordered M P₀ W)→
      (∃a b c:K,∀p∈σ,tangentSet (M.change b c a 0 0 1) P₀ X Y p) ∧
      ∀e∈E,ordered M P₀ W e:=by
  have bp':0<2*B:=by omega
  obtain ⟨N,_,s⟩:=settled law cg bar cp rp bp' B
  obtain ⟨L,f⟩:=rigid_set law cg bar cp R J (2*B) bp'
  refine ⟨1+L+2*B*N,by omega,?_⟩
  intro σ E X Y W T D M n r j b g den
  let l:=Net.part E (ordered M D W)
  have i:l.Sublist E:=List.filter_sublist
  have h:σ.length^2≤B*l.length:=den
  obtain ⟨u,us,F,fl,v,g',d,k⟩:=Array101.Wave.strong (r.restrict i) (by omega) h
  have a:N≤u.length:=Nat.le_of_mul_le_mul_left (by omega) bp'
  have same:∀e∈F,ordered M D W e:=fun e q=>(Net.mem.mp (fl.subset q)).2
  obtain ⟨α,β,γ,t⟩:=matching v b (fun p o=>g p (us.subset o)) same (s a v k d)
  have w:u.length≤count σ (tangentSet (M.change β γ α 0 0 1) D X Y):=by
    apply List.Nodup.length_le_of_subset (r.gr.nv.sublist us)
    intro i q
    exact List.mem_filter.mpr ⟨us.subset q,_root_.decide_eq_true (t _ q)⟩
  have y:=f (by omega) r j b g (Nat.le_trans g' (Nat.mul_le_mul_left (2*B) w))
  refine ⟨⟨α,β,γ,y⟩,?_⟩
  intro e he
  have p:=(direction_at r b g y _ he).1
  simp only [ordered,Motor.change,Motor.m₀] at p ⊢
  grind
end Parallel
end
end Aperture101.Motion

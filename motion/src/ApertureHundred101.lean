import ApertureAmber101
/- Four approximate annihilators with unrelated moving real coefficients require small mass. -/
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

theorem collect {I:Type} {l:List I} {b:I→Quad V→Prop}
    (u:∀j∈l,Q*count t (b j)≤t.length) (r:∀e∈v,∃j∈l,b j e)
    (s:v.Sublist t) (p:t.Nodup):
    Q*v.length≤l.length*t.length:=by
  let f:=fun (l:List I) e=>∃j∈l,b j e
  have j(l:List I) (g:∀j∈l,Q*count t (b j)≤t.length) :
      Q*count t (f l)≤l.length*t.length:=by
    induction l with
    | nil=>rw [count,List.filter_eq_nil_iff.mpr (by simp [f])];simp
    | cons i l ih=>
      have k:=Radar.count_union (p:=f (i::l)) (q:=b i) (w:=f l) t (fun _ _=>by simp [f])
      rw [List.length_cons,Nat.add_mul l.length,Nat.one_mul,Nat.add_comm (l.length*t.length)]
      apply Nat.le_trans (Nat.mul_le_mul_left _ k)
      rw [Nat.mul_add]
      exact Nat.add_le_add (g i (by simp)) (ih fun _ x=>g _ (List.mem_cons_of_mem _ x))
  apply Nat.le_trans _ (j l u)
  apply Nat.mul_le_mul_left
  apply (p.sublist s).length_le_of_subset (l₂:=part t (f l))
  exact fun e i=>mem.mpr ⟨s.subset i,r e i⟩


theorem near_trio (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (B D Q k d:Nat) (b:0<B) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀{A:Ultra} {I:Nat} {H:Signal K}
      {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {M:Index3→Quad V→K},
      Spray A (B:K) H D I t x y w X Y W → N<t.length → v.Sublist t →
      (∀i∈sectors k,Rowwise v Quad.a w d (M i)) → (∀i∈sectors k,Rowwise v Quad.b w d (M i)) →
      (∀e∈v,shell_near k δ (fun i=>M i e) (anglesAt x e)) → Q*v.length<t.length:=by
  obtain ⟨N,δ,p,z⟩:=anti_three law cg bar cp B D (((paintings k).length+1)*Q) k
    (allowance d) b d₀ (Nat.mul_pos (by omega) q)
  refine ⟨N,δ,p,?_⟩
  intro A I H t v x y w X Y W M g n s a b h
  let P:=fun j e=>e∈v ∧ Winners k (fun i=>M i e) j
  have cover (e:Quad V) (i:e∈v):∃j∈paintings k,P j e:=by
    obtain ⟨j,m,o⟩:=chosen (h e i)
    exact ⟨j,m,i,o⟩
  have bill (σ:Role→Trio) (_:σ∈paintings k):
      ((paintings k).length+1)*Q*count t (P σ)≤t.length:=by
    let E:=part t (P σ)
    have e:E.Sublist t:=List.filter_sublist
    have info (u:Quad V) (a:u∈E) : P σ u :=(mem.mp a).2
    have v₀ : E⊆v:=fun _ s=>(info _ s).1
    have cuts {q₁:Quad V→V} (q:∀i∈sectors k,Rowwise v q₁ w d (M i)):
        Stripewise E q₁ w k (allowance d) (fun i f=>fraction3 (fun j=>M j f) σ i):=by
      intro i m u
      by_cases nonempty:∃f,f∈E
      · obtain ⟨f,l⟩:=nonempty
        have r:(i.1,σ i.1)∈sectors k:=in_sector.mpr ((info _ l).2 i.1).1
        exact ((q i m).restrict v₀).quotient cp ((q _ r).restrict v₀)
          (fun _ v=>((info _ v).2 i.1).2.1) u
      exact ⟨[],by simp,fun _ a=>by simp at a,fun f g=>False.elim (nonempty ⟨_,g⟩)⟩
    apply Nat.le_of_lt
    apply z (M:=fun i f=>fraction3 (fun j=>M j f) σ i) g n e (cuts a) (cuts b)
    exact fun _ i=>⟨winner_bounds (info _ i).2,winner_close (info _ i).2 (h _ (v₀ i)) p⟩
  have m:=collect (l:=paintings k) (b:=P) bill cover s g.sample.nd
  rw [Nat.mul_assoc] at m
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt m
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)))

end
end Aperture101.Glint

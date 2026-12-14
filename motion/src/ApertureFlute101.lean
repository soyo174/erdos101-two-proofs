import ApertureSonata101
/- One pencil of bounded support per label suffices, including after arbitrary hereditary thinning. -/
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

private theorem stake_le {H' V' : Type} {l : List H'} {s t : List V'} {f : H' → V' → Prop}
    (d : l.Nodup) (h : Array101.OrderCut.Simple l f s t) :
    total l (fun p => count s (f p) * count t (f p)) ≤ s.length * t.length := by
  have g (p : H') : count s (f p) * count t (f p) =
      total s (fun i => total t (fun j => yes (f p i ∧ f p j))) := by
    have e (i j : V') : yes (f p i ∧ f p j) = yes (f p i) * yes (f p j) := by
      by_cases a : f p i <;> by_cases b : f p j <;> simp [yes,a,b]
    simp only [e,count_total,total_const,Array101.OrderCut.right]
  simp only [g]
  rw [total_flip l s (fun p i => total t (fun j => yes (f p i ∧ f p j)))]
  refine total_le s _ t.length fun i hi => ?_
  rw [total_flip l t (fun p j => yes (f p i ∧ f p j))]
  refine Nat.le_trans (total_le _ _ 1 ?_) (by simp)
  intro j hj
  rw [←count_total]
  exact only_one d fun p hp q hq a b => h _ hi _ hj _ hp _ hq a.1 a.2 b.1 b.2

theorem tiny_three {n k p a b c:Nat} (l:p≤a*b) (r:p≤a*c) (m:k*k*k*p≤n*n):
    k*p≤n*a+b*c:=by
  apply Nat.le_of_not_gt
  intro bad
  have x:n*a<k*p:=by omega
  have y:b*c<k*p:=by omega
  have t:=Nat.mul_lt_mul_of_lt_of_le x (Nat.le_of_lt x) (show 0<k*p by omega)
  have u:=Nat.mul_lt_mul_of_lt_of_le t (Nat.le_of_lt y) (show 0<k*p by omega)
  have b:=Nat.mul_le_mul m (Nat.mul_le_mul l r)
  grind

variable {q'':Quad V→V}

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bank_small (p:∀e∈v,q e∈s): (bank v q).length≤s.length:=by
  apply (nodup _ _).length_le_of_subset
  intro i h
  obtain ⟨e,m,rfl⟩:=bank_in.mp h
  exact p _ m

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem one_line (p:Spray A R H D I t x y w X Y W) (a:k*k*k≤I)
    (s:List V) (l:t.length≤s.length*s.length) (b:s.length^2≤D*t.length)
    (e:v.Sublist t) (aq:∀e∈v,q e∈s) (bq:∀e∈v,q' e∈s) (cq:∀e∈v,q'' e∈s)
    (ab:Array101.OrderCut.Clear t q q') (ac:Array101.OrderCut.Clear t q q'')
    (h₁:Covers v dots q') (h₂:Covers v dots q'')
    (cr:Simple (sites v w) (sees dots v w) (bank v q') (bank v q''))
    (u:∀i,(L₀ i).length≤d) (hi:∀e∈v,w e∈L₀ (q e)):
    k*v.length≤(d+1)*D*t.length:=by
  let α:=fun r=>count s (fun i=>r∈L₀ i)
  let β:=fun r=>count (bank v q') (sees dots v w r)
  let γ:=fun r=>count (bank v q'') (sees dots v w r)
  have one(z:K×K) :
      k*(block v w z).length≤s.length*α z+β z*γ z:=by
    have j:(block v w z).Sublist t:=Array101.OrderCut.sub.trans e
    have m {q':Quad V→V}(h:Array101.OrderCut.Clear t q q'):
        (block v w z).length≤α z*(bank (block v w z) q').length:=by
      have clear :Array101.OrderCut.Clear (block v w z) q q':=
        fun _ i _ f=>h _ (j.subset i) _ (j.subset f)
      exact Nat.le_trans (capacity (p.sample.nd.sublist j) clear)
        (Nat.mul_le_mul_right _ (bill_line s v w q aq hi z))
    have r:(block v w z).Sublist (block t w z):=e.filter _
    unfold β γ
    rw [supported h₁,supported h₂]
    exact tiny_three (m ab) (m ac) (Nat.le_trans (Nat.mul_le_mul a r.length_le) (Nat.le_trans (p.thin z) l))
  let r:=sites v w
  have m:=Array101.OrderCut.complete v (z:=w) (s:=r) (fun _ i=>site.mpr ⟨_,i,rfl⟩)
  apply Nat.le_trans (Nat.mul_le_mul_left _ m)
  rw [←total_const]
  apply Nat.le_trans (total_mono r (fun i _=>one i))
  rw [total_plus,total_const]
  have u₁:=ink s r L₀ (sites_stable v w) u
  have u₂:=Nat.le_trans (stake_le (sites_stable v w) cr) (Nat.mul_le_mul (bank_small bq) (bank_small cq))
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ u₁) u₂)
  rw [Nat.pow_two] at b
  have:=Nat.mul_le_mul_left (d+1) b
  grind

theorem take_rows (p:Spray A R H D I t x y w X Y W) (a:k*k*k≤I) (e:v.Sublist t)
    (h:q=Quad.a ∨ q=Quad.b ∨ q=Quad.c ∨ q=Quad.d)
    (u:∀i,(L₀ i).length≤d) (hi:∀e∈v,w e∈L₀ (q e)):
    k*v.length≤(d+1)*D*t.length:=by
  obtain ⟨_,s,z,t',_⟩:=Ultra.exists_at p.native_chart
  have n:t.length ≤ s.length*s.length:=by
    rw [←Nat.pow_two];exact (sides z.gr).2.2
  have ca:=p.sample.ac
  have ab:Array101.OrderCut.Clear t Quad.a Quad.b:=by
    intro i l j g m n
    exact z.gr.uq i l j g (i.a,i.b) (by simp [CapAD101.edges]) (by simp [CapAD101.edges,m,n])
  have bc:Array101.OrderCut.Clear t Quad.b Quad.c:=(sides z.gr).2.1
  have lanes:=lane (show Gap dots v x from
    fun _ m _ n=>p.sample.gap _ (e.subset m) _ (e.subset n))
  have tr:Array101.OrderCut.Tracks x y (sites v w) (sees dots v w):=by
    rintro _ _ _ ⟨_,m,rfl,h⟩
    exact p.rows _ (e.subset m) _ h
  have f:=tr.simple lanes
  obtain ⟨a₀,b₀,c₀,_⟩:=lanes.covers
  have A:∀r∈v,(r:Quad V).a∈s:=fun _ m=>(z.gr.g.vertices _ (e.subset m)).1
  have B:∀r∈v,(r:Quad V).b∈s:=fun _ m=>(z.gr.g.vertices _ (e.subset m)).2.1
  have C:∀r∈v,(r:Quad V).c∈s:=fun _ m=>(z.gr.g.vertices _ (e.subset m)).2.2.1
  have D:∀r∈v,(r:Quad V).d∈s:=fun _ m=>(z.gr.g.vertices _ (e.subset m)).2.2.2
  rcases h with rfl|rfl|rfl|rfl
  · exact one_line p a s n t' e A B C ab ca b₀ c₀ f.bc u hi
  · exact one_line p a s n t' e B A C (fun i l j g x y=>ab i l j g y x)
      bc a₀ c₀ f.ac u hi
  · exact one_line p a s n t' e C A B (fun i l j g x y=>ca i l j g y x)
      (fun i l j g x y=>bc i l j g y x) a₀ b₀ f.ab u hi
  have ad:Array101.OrderCut.Clear t Quad.a Quad.d:=by
    intro i l j g m n
    exact z.gr.uq i l j g (i.a,i.d) (by simp [CapAD101.edges]) (by simp [CapAD101.edges,m,n])
  exact one_line p a s n t' e D A B (fun i l j g x y=>ad i l j g y x)
    (fun i l j g x y=>p.sample.bd i l j g y x) a₀ b₀ f.ab u hi

end
end Aperture101.Glint

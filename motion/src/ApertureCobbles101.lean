import ApertureCairn101
/- Normalized coefficients polynomial separately along each of the first two stars may vary with the entire chart. -/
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


variable {o:Role}
def singular (V:Type) (o:Role) (B D Q k h:Nat) (δ:K) (N:Nat):Prop:=
  ∀{A:Ultra} {I:Nat} {H:Signal K}
    {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
    {M:Index3→Quad V→K},
    Spray A (B:K) H D I t x y w X Y W → N<t.length → v.Sublist t →
    Stripewise v Quad.a w k h M → Stripewise v Quad.b w k h M →
    (∀e∈v,Manifest k (fun i=>M i e) ∧ Box δ (surface k (fun i=>M i e) (anglesAt x e) o)) →
    Q*v.length<t.length

theorem anti_one (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (o:Role) (B D Q k h:Nat) (b:0<B) (d:0<D) (q:0<Q):
    ∃N:Nat,∃δ:K,0<δ ∧ singular V o B D Q k h δ N:=by
  have dq:=Nat.mul_pos d q
  obtain ⟨J,δ,p,g⟩:=sector_uniform law cg bar cp (Day.cost_pos dq) b k o
  obtain ⟨N,i⟩:=isolate (T:=(B:K)) cg cp 1 p J (D*Q) (sectors k).length h dq
  refine ⟨N^2,δ,p,?_⟩
  intro A I H t v x y w X Y W M s a r mA mB o
  obtain ⟨S,α,β,Z,shot⟩:=s.flash p
  have low:N≤S.length:=by
    apply Nat.le_of_not_gt
    intro no
    have := Nat.pow_le_pow_left (Nat.le_of_lt no) 2
    have := Physical.sides shot.raw.gr
    omega
  apply Nat.lt_of_not_ge
  intro bad
  have dd:S.length^2≤D*Q*v.length:=by
    rw [Nat.mul_assoc]
    exact Nat.le_trans shot.den (Nat.mul_le_mul_left D bad)
  have pulse:Pulses v w h (sectors k).length (fun j=>M (barcode k j)):=
    ⟨fun _ a=>mA _ (barcode_mem a),fun _ a=>mB _ (barcode_mem a)⟩
  obtain ⟨U,F,f,_,sub,t',raw',j,c,close⟩:=i (shot.raw.restrict r) (shot.sweep.sub r.subset) dd low
    pulse (fun e h _ m=>(o e h).1.1 _ (barcode_mem m))
  apply g _ (o f (sub.subset t')).1 raw' j c
  intro e t₀
  have a':=sub.subset t₀
  have b':=r.subset a'
  refine ⟨(fun i=>M i e),anglesAt x e,?_,(o e a').2,?_,?_,?_,?_⟩
  · intro i n
    obtain ⟨j,h,rfl⟩:=find_code n
    exact close _ t₀ _ h
  · exact shot.near _ b' _ (.inl rfl)
  · exact shot.near _ b' _ (.inr (.inl rfl))
  · exact shot.near _ b' _ (.inr (.inr (.inl rfl)))
  · exact shot.near _ b' _ (.inr (.inr (.inr rfl)))

variable {σ:Role→Trio}
def local_hit (o:Role) (k:Nat) (δ:K) (M:Index3→K) (θ:Role→K):=
  (∀p:Role,∃i∈cube k,M (p,i)≠0) ∧ ∃i∈cube k,M (o,i)≠0 ∧
       Box (δ*magnitude (M (o,i))) (surface k M θ o)

theorem selected_close (h:Winners k M₀ σ) (a:local_hit o k δ M₀ θ) (j:0<δ):
    Box δ (surface k (fraction3 M₀ σ) θ o):=by
  rw [fraction3_surface]
  obtain ⟨i,m,_,z⟩:=a.2
  exact magnify (h o).2.1 (z.widen (OrderedRing.mul_le_mul_of_nonneg_left
    ((h o).2.2 i m) (Std.le_of_lt j)))

theorem near_single (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (o:Role) (B D Q k d:Nat) (b:0<B) (d₀:0<D) (q:0<Q) :
    ∃N:Nat,∃δ:K,0<δ ∧
    ∀{A:Ultra} {I:Nat} {H:Signal K}
      {t v:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {X Y:Nat→V→K} {W:Nat→Quad V→K×K}
      {M:Index3→Quad V→K},
      Spray A (B:K) H D I t x y w X Y W → N<t.length → v.Sublist t →
      (∀i∈sectors k,Rowwise v Quad.a w d (M i)) → (∀i∈sectors k,Rowwise v Quad.b w d (M i)) →
      (∀e∈v,local_hit o k δ (fun i=>M i e) (anglesAt x e)) → Q*v.length<t.length:=by
  obtain ⟨N,δ,p,z⟩:=anti_one law cg bar cp o B D (((paintings k).length+1)*Q) k
    (allowance d) b d₀ (Nat.mul_pos (by omega) q)
  refine ⟨N,δ,p,?_⟩
  intro A I H t v x y w X Y W M g n s a b h
  let P:=fun j e=>e∈v ∧ Winners k (fun i=>M i e) j
  have cover (e:Quad V) (i:e∈v):∃j∈paintings k,P j e:=by
    have a(p:Role):∃j,Trophy k (fun j=>M (p,j) e) j:=trophy ((h e i).1 p)
    obtain ⟨σ,hσ⟩:=Classical.axiomOfChoice a
    exact ⟨σ,paint (fun p=>(hσ p).1),i,hσ⟩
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
    exact fun _ i=>⟨winner_bounds (info _ i).2,selected_close (info _ i).2 (h _ (v₀ i)) p⟩
  have m:=collect (l:=paintings k) (b:=P) bill cover s g.sample.nd
  rw [Nat.mul_assoc] at m
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt m
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)))

end
end Aperture101.Glint
